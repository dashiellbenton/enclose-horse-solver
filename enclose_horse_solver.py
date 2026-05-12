#!/usr/bin/env python3
"""Tkinter helper/solver for the web game enclose.horse.

The app has two entry modes:
  * Manual: click cells to cycle grass/water/wall/horse/bonus tiles and set wall budget.
  * Screenshot: pick a screenshot, drag/crop the board, tune grid dimensions, then classify.

The solver searches for the highest scoring connected pasture containing the horse that
can be separated from every edge by placing at most the requested number of boxes.
Movement is 4-neighbour only. Permanent walls/water block movement and are free
parts of a boundary; proposed boxes are shown as grey cells in the UI and as "B" in
text output.

No third-party packages are required for manual entry or CLI solving. Screenshot
auto-detection uses Tkinter by default and can use Pillow plus the Tesseract OCR
executable when they are installed.
"""
from __future__ import annotations

import argparse
import dataclasses
import heapq
import importlib.util
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import tkinter as tk
from collections import deque
from tkinter import filedialog, messagebox, ttk
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

Coord = Tuple[int, int]

TILE_GRASS = "grass"
TILE_WALL = "wall"
TILE_HORSE = "horse"
TILE_CHERRY = "cherry"
TILE_APPLE = "apple"
TILE_BEE = "bee"
TILE_PORTAL_A = "portal_a"
TILE_PORTAL_B = "portal_b"

PASSABLE = {TILE_GRASS, TILE_HORSE, TILE_CHERRY, TILE_APPLE, TILE_BEE, TILE_PORTAL_A, TILE_PORTAL_B}
BLOCKING = {TILE_WALL}
TILE_ORDER = [TILE_GRASS, TILE_WALL, TILE_HORSE, TILE_CHERRY, TILE_APPLE, TILE_BEE, TILE_PORTAL_A, TILE_PORTAL_B]
TILE_LABEL = {
    TILE_GRASS: ".",
    TILE_WALL: "#",
    TILE_HORSE: "H",
    TILE_CHERRY: "c",
    TILE_APPLE: "a",
    TILE_BEE: "b",
    TILE_PORTAL_A: "p",
    TILE_PORTAL_B: "q",
}
TILE_SCORE = {
    TILE_GRASS: 1,
    TILE_HORSE: 1,
    TILE_CHERRY: 4,  # grass point +3 bonus
    TILE_APPLE: 11,  # grass point +10 bonus
    TILE_BEE: -4,  # grass point -5 penalty
    TILE_PORTAL_A: 1,
    TILE_PORTAL_B: 1,
}
COLORS = {
    TILE_GRASS: "#1f7a3d",
    TILE_WALL: "#083a56",
    TILE_HORSE: "#1f7a3d",
    TILE_CHERRY: "#1f7a3d",
    TILE_APPLE: "#1f7a3d",
    TILE_BEE: "#1f7a3d",
    TILE_PORTAL_A: "#1f7a3d",
    TILE_PORTAL_B: "#1f7a3d",
}


@dataclasses.dataclass
class Solution:
    score: int
    inside: Set[Coord]
    boxes: Set[Coord]
    escaped: bool = False
    explored_states: int = 0
    timed_out: bool = False


@dataclasses.dataclass
class SearchState:
    inside_f: frozenset[Coord]
    boxes_f: frozenset[Coord]
    undecided_f: frozenset[Coord]
    score: int
    upper: int


class EncloseSolver:
    """Branch-and-bound solver over connected horse components.

    A state is a connected set of inside cells containing the horse. Every passable
    neighbour outside that set is either:
      * undecided: it may be absorbed into the pasture later; or
      * a box: it is excluded and will be blocked.

    When the undecided frontier is empty, boxes form a complete cut. Edge cells may
    not be absorbed, because an inside edge cell means the horse can leave the board.
    """

    def __init__(self, grid: Sequence[Sequence[str]], budget: int, time_limit: float = 10.0):
        self.grid = [list(row) for row in grid]
        self.rows = len(self.grid)
        self.cols = len(self.grid[0]) if self.rows else 0
        self.budget = max(0, budget)
        self.time_limit = max(0.1, time_limit)
        self.horse = self.find_horse()
        self.portal_pairs = self.find_portals()
        self.explored = 0
        self.deadline = 0.0
        self.timed_out = False

    def find_horse(self) -> Coord:
        found: List[Coord] = []
        for r, row in enumerate(self.grid):
            for c, tile in enumerate(row):
                if tile == TILE_HORSE:
                    found.append((r, c))
        if len(found) != 1:
            raise ValueError(f"Expected exactly one horse tile, found {len(found)}.")
        return found[0]

    def find_portals(self) -> Dict[Coord, Coord]:
        groups: Dict[str, List[Coord]] = {TILE_PORTAL_A: [], TILE_PORTAL_B: []}
        for r, row in enumerate(self.grid):
            for c, tile in enumerate(row):
                if tile in groups:
                    groups[tile].append((r, c))
        pairs: Dict[Coord, Coord] = {}
        if groups[TILE_PORTAL_A] and groups[TILE_PORTAL_B]:
            for a, b in zip(groups[TILE_PORTAL_A], groups[TILE_PORTAL_B]):
                pairs[a] = b
                pairs[b] = a
        return pairs

    def in_bounds(self, p: Coord) -> bool:
        r, c = p
        return 0 <= r < self.rows and 0 <= c < self.cols

    def is_edge(self, p: Coord) -> bool:
        r, c = p
        return r == 0 or c == 0 or r == self.rows - 1 or c == self.cols - 1

    def passable(self, p: Coord) -> bool:
        r, c = p
        return self.grid[r][c] in PASSABLE

    def boxable(self, p: Coord) -> bool:
        r, c = p
        return self.grid[r][c] == TILE_GRASS

    def required_edge_boxes(self, inside: Set[Coord], boxes: Set[Coord]) -> Optional[Set[Coord]]:
        forced = {x for x in self.frontier(inside, boxes) if self.is_edge(x)}
        return forced if all(self.boxable(x) for x in forced) else None

    def neighbours(self, p: Coord) -> Iterable[Coord]:
        r, c = p
        for q in ((r - 1, c), (r + 1, c), (r, c - 1), (r, c + 1)):
            if self.in_bounds(q):
                yield q
        if p in self.portal_pairs:
            yield self.portal_pairs[p]

    def weight(self, p: Coord) -> int:
        r, c = p
        return TILE_SCORE.get(self.grid[r][c], 0)

    def frontier(self, inside: Set[Coord], boxes: Set[Coord]) -> Set[Coord]:
        out: Set[Coord] = set()
        for p in inside:
            for q in self.neighbours(p):
                if q not in inside and q not in boxes and self.passable(q):
                    out.add(q)
        return out

    def positive_reachable_bound(self, inside: Set[Coord], boxes: Set[Coord]) -> int:
        """Admissible loose bound: add all positive passable cells reachable without boxes."""
        seen = set(inside)
        q = deque(inside)
        extra = 0
        while q:
            p = q.popleft()
            for n in self.neighbours(p):
                if n in seen or n in boxes or not self.passable(n):
                    continue
                seen.add(n)
                if self.weight(n) > 0:
                    extra += self.weight(n)
                q.append(n)
        return extra

    def greedy_seed(self) -> Solution:
        """Quickly produce a decent valid solution by adding positive frontier cells."""
        inside = {self.horse}
        boxes: Set[Coord] = set()
        best: Optional[Solution] = None

        def remember_candidate() -> None:
            nonlocal best
            fr = self.frontier(inside, boxes)
            if len(boxes) + len(fr) <= self.budget and all(self.boxable(p) for p in fr):
                candidate_boxes = boxes | fr
                candidate = Solution(score=sum(self.weight(p) for p in inside), inside=set(inside), boxes=set(candidate_boxes))
                if best is None or candidate.score > best.score:
                    best = candidate

        remember_candidate()
        while True:
            fr = self.frontier(inside, boxes)
            legal_adds = [p for p in fr if not self.is_edge(p) and self.weight(p) >= 0]
            if not legal_adds:
                break
            # Prefer high score and low new frontier growth.
            def key(p: Coord) -> Tuple[int, int]:
                new_boxes = len(self.frontier(inside | {p}, boxes))
                return (self.weight(p) * 10 - new_boxes, -new_boxes)
            p = max(legal_adds, key=key)
            new_frontier = self.frontier(inside | {p}, boxes)
            forced_boxes = {x for x in new_frontier if self.is_edge(x)}
            if not all(self.boxable(x) for x in forced_boxes) or len(boxes | forced_boxes) > self.budget:
                break
            inside.add(p)
            boxes |= forced_boxes
            remember_candidate()
        if best is None:
            return Solution(score=-10**9, inside={self.horse}, boxes=set(), escaped=True)
        return best

    def solve(self) -> Solution:
        if self.is_edge(self.horse):
            return Solution(score=-10**9, inside={self.horse}, boxes=set(), escaped=True)
        self.deadline = time.time() + self.time_limit
        best = self.greedy_seed()
        if best.escaped:
            best = Solution(score=sum([self.weight(self.horse)]), inside={self.horse}, boxes=set(), escaped=True)

        start_inside = {self.horse}
        start_boxes = self.required_edge_boxes(start_inside, set())
        if start_boxes is None or len(start_boxes) > self.budget:
            return Solution(score=-10**9, inside=start_inside, boxes=start_boxes, escaped=True)
        start_undecided = self.frontier(start_inside, start_boxes)
        start_score = self.weight(self.horse)
        start_upper = start_score + self.positive_reachable_bound(start_inside, start_boxes)

        counter = 0
        heap: List[Tuple[int, int, SearchState]] = []
        heapq.heappush(heap, (-start_upper, counter, SearchState(
            frozenset(start_inside), frozenset(start_boxes), frozenset(start_undecided), start_score, start_upper
        )))
        seen: Set[Tuple[frozenset[Coord], frozenset[Coord]]] = set()

        while heap:
            if time.time() > self.deadline:
                self.timed_out = True
                break
            _, _, state = heapq.heappop(heap)
            if state.upper <= best.score and not best.escaped:
                continue
            key = (state.inside_f, state.boxes_f)
            if key in seen:
                continue
            seen.add(key)
            self.explored += 1
            inside = set(state.inside_f)
            boxes = set(state.boxes_f)
            undecided = set(state.undecided_f)
            if not undecided:
                if state.score > best.score or best.escaped:
                    best = Solution(state.score, inside, boxes)
                continue
            # Choose a promising frontier cell. Positive/high-degree cells get decided first.
            p = max(undecided, key=lambda x: (self.weight(x), sum(1 for _ in self.neighbours(x))))
            remaining = undecided - {p}

            # Branch 1: absorb p into pasture, unless it reaches the edge.
            if not self.is_edge(p):
                new_inside = inside | {p}
                new_boxes = set(boxes)
                # Any newly exposed edge cell must be boxed immediately.
                forced = self.required_edge_boxes(new_inside, new_boxes)
                if forced is not None:
                    new_boxes |= forced
                if forced is not None and len(new_boxes) <= self.budget:
                    new_undecided = self.frontier(new_inside, new_boxes)
                    new_score = state.score + self.weight(p)
                    upper = new_score + self.positive_reachable_bound(new_inside, new_boxes)
                    if upper >= best.score or best.escaped:
                        counter += 1
                        heapq.heappush(heap, (-upper, counter, SearchState(
                            frozenset(new_inside), frozenset(new_boxes), frozenset(new_undecided), new_score, upper
                        )))

            # Branch 2: make p a box / excluded wall.
            if p != self.horse and self.boxable(p) and len(boxes) < self.budget:
                new_boxes = boxes | {p}
                new_undecided = self.frontier(inside, new_boxes) | (remaining & self.frontier(inside, new_boxes))
                upper = state.score + self.positive_reachable_bound(inside, new_boxes)
                if upper >= best.score or best.escaped or not best.inside:
                    counter += 1
                    heapq.heappush(heap, (-upper, counter, SearchState(
                        frozenset(inside), frozenset(new_boxes), frozenset(new_undecided), state.score, upper
                    )))

        best.explored_states = self.explored
        best.timed_out = self.timed_out
        best.escaped = bool(self.frontier(best.inside, best.boxes))
        return best


def parse_grid_text(text: str) -> Tuple[List[List[str]], int]:
    mapping = {
        ".": TILE_GRASS, "g": TILE_GRASS, "G": TILE_GRASS,
        "#": TILE_WALL, "w": TILE_WALL, "W": TILE_WALL, "~": TILE_WALL,
        "H": TILE_HORSE, "h": TILE_HORSE,
        "c": TILE_CHERRY, "C": TILE_CHERRY,
        "a": TILE_APPLE, "A": TILE_APPLE,
        "b": TILE_BEE, "B": TILE_BEE,
        "p": TILE_PORTAL_A, "P": TILE_PORTAL_A,
        "q": TILE_PORTAL_B, "Q": TILE_PORTAL_B,
    }
    budget = 0
    rows: List[List[str]] = []
    for raw in text.splitlines():
        line = raw.strip()
        if not line or line.startswith("//"):
            continue
        if line.lower().startswith("walls") or line.lower().startswith("budget"):
            budget = int("".join(ch for ch in line if ch.isdigit()) or "0")
            continue
        row = [mapping[ch] for ch in line if ch in mapping]
        if row:
            rows.append(row)
    if rows and len({len(r) for r in rows}) != 1:
        raise ValueError("All grid rows must have the same width.")
    return rows, budget


def solution_to_text(grid: Sequence[Sequence[str]], sol: Solution) -> str:
    lines = []
    for r, row in enumerate(grid):
        chars = []
        for c, tile in enumerate(row):
            p = (r, c)
            if p in sol.boxes:
                chars.append("B")
            elif p in sol.inside and tile != TILE_HORSE:
                chars.append("*")
            else:
                chars.append(TILE_LABEL.get(tile, "?"))
        lines.append("".join(chars))
    status = "TIME LIMIT - best found" if sol.timed_out else "OPTIMAL within search"
    if sol.escaped:
        status = "NO COMPLETE ENCLOSURE FOUND"
    return f"Score: {sol.score}\nBoxes used: {len(sol.boxes)}\nStates explored: {sol.explored_states}\nStatus: {status}\n\n" + "\n".join(lines)



@dataclasses.dataclass
class ScreenshotAnalysis:
    """Best-effort facts extracted from a screenshot."""

    bbox: Tuple[int, int, int, int]
    rows: int
    cols: int
    budget: Optional[int]
    grid: List[List[str]]
    ocr_text: str
    notes: List[str]


class ScreenshotAnalyzer:
    """Detect the enclose.horse board, dimensions, tiles, horse, and wall budget.

    This intentionally combines several simple signals instead of relying on one brittle
    technique: periodic green grid-line detection for the board/dimensions, colour
    segmentation for water/walls/bonuses/horse, and optional Tesseract OCR for the
    "Walls: x/y" label. The UI still lets the user correct anything the screenshot pass
    gets wrong.
    """

    def __init__(self, photo: tk.PhotoImage, path: Optional[str] = None):
        self.photo = photo
        self.path = path
        self.width = photo.width()
        self.height = photo.height()

    @staticmethod
    def available_ocr() -> bool:
        return shutil.which("tesseract") is not None

    @staticmethod
    def available_pillow() -> bool:
        return importlib.util.find_spec("PIL") is not None

    def rgb(self, x: int, y: int) -> Tuple[int, int, int]:
        x = min(max(x, 0), self.width - 1)
        y = min(max(y, 0), self.height - 1)
        value = self.photo.get(x, y)
        return (int(value[0]), int(value[1]), int(value[2]))

    @staticmethod
    def is_grid_line_pixel(rgb: Tuple[int, int, int]) -> bool:
        r, g, b = rgb
        return 35 <= r <= 95 and 80 <= g <= 165 and 35 <= b <= 125 and g - r >= 25

    @staticmethod
    def is_wall_pixel(rgb: Tuple[int, int, int]) -> bool:
        r, g, b = rgb
        return b >= 45 and g >= 30 and b > r * 1.35 and b > g * 0.92 and g < 105 and r < 70

    @staticmethod
    def is_grass_pixel(rgb: Tuple[int, int, int]) -> bool:
        r, g, b = rgb
        return 15 <= r <= 60 and 80 <= g <= 145 and 35 <= b <= 90 and g > r * 1.8

    @staticmethod
    def is_horse_pixel(rgb: Tuple[int, int, int]) -> bool:
        r, g, b = rgb
        return min(r, g, b) > 175 and max(r, g, b) - min(r, g, b) < 70

    @staticmethod
    def is_cherry_pixel(rgb: Tuple[int, int, int]) -> bool:
        r, g, b = rgb
        return r > 130 and g < 95 and b < 95 and r > g * 1.7

    @staticmethod
    def is_apple_pixel(rgb: Tuple[int, int, int]) -> bool:
        r, g, b = rgb
        return r > 170 and g > 125 and b < 80

    @staticmethod
    def is_bee_pixel(rgb: Tuple[int, int, int]) -> bool:
        r, g, b = rgb
        return r > 120 and g > 95 and b < 70

    def axis_scores(self, axis: str, start: int, end: int, other_start: int, other_end: int) -> List[float]:
        scores: List[float] = []
        step = max(1, (other_end - other_start) // 240)
        for pos in range(start, end):
            hits = 0
            total = 0
            for other in range(other_start, other_end, step):
                rgb = self.rgb(pos, other) if axis == "x" else self.rgb(other, pos)
                total += 1
                if self.is_grid_line_pixel(rgb):
                    hits += 1
            scores.append(hits / max(total, 1))
        return self.smooth(scores, radius=2)

    @staticmethod
    def smooth(values: Sequence[float], radius: int = 2) -> List[float]:
        out: List[float] = []
        for i in range(len(values)):
            lo = max(0, i - radius)
            hi = min(len(values), i + radius + 1)
            out.append(sum(values[lo:hi]) / (hi - lo))
        return out

    def infer_periodic_lines(self, scores: Sequence[float], absolute_start: int) -> Optional[List[int]]:
        if len(scores) < 80:
            return None
        span = len(scores)
        min_gap = max(12, min(80, span // 80))
        max_gap = min(80, max(min_gap + 1, span // 3))
        threshold = max(sum(scores) / len(scores) * 1.8, max(scores) * 0.35)
        best_positions: List[int] = []
        best_score = -1.0
        for gap in range(min_gap, max_gap + 1):
            for offset in range(gap):
                positions = list(range(offset, span, gap))
                if len(positions) < 4:
                    continue
                line_scores = [max(scores[max(0, p - 2):min(span, p + 3)] or [0]) for p in positions]
                active = [i for i, score in enumerate(line_scores) if score >= threshold]
                if len(active) < 4:
                    continue
                lo, hi = min(active), max(active)
                seq = positions[lo:hi + 1]
                seq_scores = line_scores[lo:hi + 1]
                strong = sum(1 for v in seq_scores if v >= threshold)
                coverage = strong / len(seq_scores)
                if coverage < 0.55:
                    continue
                # Prefer strong, long, regularly spaced line sequences. Correlation alone
                # often locks onto every-other grid line when walls make alternating
                # columns/rows more visible, so score every plausible gap directly.
                seq_score = sum(seq_scores) + len(seq) * 0.08 - gap * 0.003
                seq_score -= 0.12 * sum(1 for v in seq_scores if v < threshold)
                if seq_score > best_score:
                    best_score = seq_score
                    best_positions = [absolute_start + p for p in seq]
        return best_positions or None

    def detect_board_lines(self) -> Tuple[List[int], List[int], List[str]]:
        notes: List[str] = []
        x0, x1 = int(self.width * 0.08), int(self.width * 0.94)
        y0, y1 = int(self.height * 0.10), int(self.height * 0.86)
        x_scores = self.axis_scores("x", x0, x1, y0, y1)
        y_scores = self.axis_scores("y", y0, y1, x0, x1)
        x_lines = self.infer_periodic_lines(x_scores, x0)
        y_lines = self.infer_periodic_lines(y_scores, y0)
        if not x_lines or len(x_lines) < 4:
            notes.append("Could not confidently detect vertical grid lines; used a default crop.")
            x_lines = [int(self.width * 0.18), int(self.width * 0.86)]
        if not y_lines or len(y_lines) < 4:
            notes.append("Could not confidently detect horizontal grid lines; used a default crop.")
            y_lines = [int(self.height * 0.13), int(self.height * 0.82)]
        return x_lines, y_lines, notes

    def classify_tiles(self, bbox: Tuple[int, int, int, int], rows: int, cols: int) -> Tuple[List[List[str]], List[str]]:
        x0, y0, x1, y1 = bbox
        notes: List[str] = []
        grid = [[TILE_GRASS for _ in range(cols)] for _ in range(rows)]
        horse_candidates: List[Tuple[float, Coord]] = []
        cell_w = (x1 - x0) / cols
        cell_h = (y1 - y0) / rows
        for r in range(rows):
            for c in range(cols):
                counts = {"wall": 0, "grass": 0, "horse": 0, "cherry": 0, "apple": 0, "bee": 0, "total": 0}
                # Sample the interior of the cell so grid lines do not dominate.
                for sy in (0.28, 0.40, 0.52, 0.64, 0.76):
                    for sx in (0.28, 0.40, 0.52, 0.64, 0.76):
                        px = int(x0 + (c + sx) * cell_w)
                        py = int(y0 + (r + sy) * cell_h)
                        rgb = self.rgb(px, py)
                        counts["total"] += 1
                        if self.is_wall_pixel(rgb):
                            counts["wall"] += 1
                        if self.is_grass_pixel(rgb):
                            counts["grass"] += 1
                        if self.is_horse_pixel(rgb):
                            counts["horse"] += 1
                        if self.is_cherry_pixel(rgb):
                            counts["cherry"] += 1
                        if self.is_apple_pixel(rgb):
                            counts["apple"] += 1
                        if self.is_bee_pixel(rgb):
                            counts["bee"] += 1
                total = max(1, counts["total"])
                if counts["wall"] / total >= 0.28:
                    grid[r][c] = TILE_WALL
                elif counts["cherry"] >= 2:
                    grid[r][c] = TILE_CHERRY
                elif counts["apple"] >= 6:
                    grid[r][c] = TILE_APPLE
                elif counts["bee"] >= 6:
                    grid[r][c] = TILE_BEE
                else:
                    grid[r][c] = TILE_GRASS
                if counts["horse"]:
                    # Prefer white pixels on grass, not the white UI text outside the board.
                    horse_candidates.append((counts["horse"] + counts["grass"] * 0.05, (r, c)))
        if horse_candidates:
            _, horse = max(horse_candidates)
            hr, hc = horse
            grid[hr][hc] = TILE_HORSE
        else:
            notes.append("Horse was not detected; placed it in the centre for manual correction.")
            grid[rows // 2][cols // 2] = TILE_HORSE
        return grid, notes

    def run_tesseract(self, image_path: str) -> str:
        exe = shutil.which("tesseract")
        if not exe:
            return ""
        command = [exe, image_path, "stdout", "--psm", "6"]
        completed = subprocess.run(command, check=False, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
        return completed.stdout.strip()

    def crop_for_ocr(self, bbox: Tuple[int, int, int, int]) -> Optional[str]:
        if not self.path:
            return None
        # OCR works much better on the wall counter than on the full screenshot. Pillow is
        # optional; if it is not present, Tesseract is run against the original image.
        if not self.available_pillow():
            return self.path
        from PIL import Image

        img = Image.open(self.path).convert("RGB")
        x0, y0, x1, y1 = bbox
        left = max(0, x0 - int((x1 - x0) * 0.04))
        top = min(self.height - 1, y1 + int((y1 - y0) * 0.01))
        right = min(self.width, x0 + int((x1 - x0) * 0.34))
        bottom = min(self.height, y1 + int((y1 - y0) * 0.12))
        if bottom <= top or right <= left:
            return self.path
        crop = img.crop((left, top, right, bottom))
        crop = crop.resize((crop.width * 3, crop.height * 3))
        tmp = tempfile.NamedTemporaryFile(delete=False, suffix=".png")
        tmp.close()
        crop.save(tmp.name)
        return tmp.name

    def detect_budget(self, bbox: Tuple[int, int, int, int]) -> Tuple[Optional[int], str, List[str]]:
        notes: List[str] = []
        if not self.available_ocr():
            notes.append("Tesseract OCR was not found; wall budget must be checked manually.")
            return None, "", notes
        ocr_path = self.crop_for_ocr(bbox) or self.path
        if not ocr_path:
            return None, "", ["No image path was available for OCR."]
        text = self.run_tesseract(ocr_path)
        if ocr_path != self.path:
            os.unlink(ocr_path)
        match = re.search(r"(?:walls?|wa1ls?)\D*(\d+)\D*/\D*(\d+)", text, re.IGNORECASE)
        if not match:
            match = re.search(r"(\d+)\D*/\D*(\d+)", text)
        if not match:
            # The handwritten font is commonly OCR'd as II/II or S/I]. Normalize the
            # counter area and try again before giving up.
            normalized = text.translate(str.maketrans({
                "I": "1", "l": "1", "|": "1", "!": "1", "]": "1", "[": "1",
                "S": "5", "s": "5", "O": "0", "o": "0",
            }))
            match = re.search(r"(?:wa115?|walls?)\D*([0-9]+)\D*/\D*([0-9]+)", normalized, re.IGNORECASE)
            if not match:
                match = re.search(r"([0-9]+)\D*/\D*([0-9]+)", normalized)
        if match:
            used, total = int(match.group(1)), int(match.group(2))
            # The screenshot can be before or after boxes have been placed. The game label
            # is "remaining/total", so the solver needs the total allowed walls.
            return total, text, notes
        notes.append("OCR ran but did not find a 'Walls: x/y' counter; check the wall budget manually.")
        return None, text, notes

    def analyze(self) -> ScreenshotAnalysis:
        x_lines, y_lines, notes = self.detect_board_lines()
        if len(x_lines) >= 4 and len(y_lines) >= 4:
            bbox = (min(x_lines), min(y_lines), max(x_lines), max(y_lines))
            cols = max(1, len(x_lines) - 1)
            rows = max(1, len(y_lines) - 1)
        else:
            bbox = (int(self.width * 0.18), int(self.height * 0.13), int(self.width * 0.86), int(self.height * 0.82))
            rows, cols = 20, 17
        # Guard against clearly bogus line counts from decorative grass in the background.
        if not (3 <= rows <= 60 and 3 <= cols <= 60):
            notes.append(f"Detected implausible dimensions {rows}x{cols}; using 20x17 defaults.")
            rows, cols = 20, 17
        grid, tile_notes = self.classify_tiles(bbox, rows, cols)
        budget, ocr_text, ocr_notes = self.detect_budget(bbox)
        return ScreenshotAnalysis(bbox, rows, cols, budget, grid, ocr_text, notes + tile_notes + ocr_notes)


class BoardCanvas(tk.Canvas):
    def __init__(self, master, rows_var: tk.IntVar, cols_var: tk.IntVar, **kwargs):
        super().__init__(master, **kwargs)
        self.rows_var = rows_var
        self.cols_var = cols_var
        self.grid: List[List[str]] = []
        self.solution: Optional[Solution] = None
        self.selected_tile = tk.StringVar(value=TILE_WALL)
        self.bind("<Button-1>", self.on_left)
        self.bind("<Button-3>", self.on_right)
        self.bind("<Configure>", lambda _e: self.draw())
        self.reset_grid()

    def reset_grid(self) -> None:
        rows, cols = self.rows_var.get(), self.cols_var.get()
        self.grid = [[TILE_GRASS for _ in range(cols)] for _ in range(rows)]
        if rows and cols:
            self.grid[rows // 2][cols // 2] = TILE_HORSE
        self.solution = None
        self.draw()

    def set_grid(self, grid: List[List[str]]) -> None:
        self.grid = [list(row) for row in grid]
        self.rows_var.set(len(grid))
        self.cols_var.set(len(grid[0]) if grid else 0)
        self.solution = None
        self.draw()

    def cell_size_and_offset(self) -> Tuple[float, float, float]:
        rows, cols = len(self.grid), len(self.grid[0]) if self.grid else 0
        w, h = max(1, self.winfo_width()), max(1, self.winfo_height())
        size = min(w / max(cols, 1), h / max(rows, 1))
        ox = (w - cols * size) / 2
        oy = (h - rows * size) / 2
        return size, ox, oy

    def event_to_cell(self, event) -> Optional[Coord]:
        if not self.grid:
            return None
        size, ox, oy = self.cell_size_and_offset()
        c = int((event.x - ox) // size)
        r = int((event.y - oy) // size)
        if 0 <= r < len(self.grid) and 0 <= c < len(self.grid[0]):
            return (r, c)
        return None

    def on_left(self, event) -> None:
        p = self.event_to_cell(event)
        if p is None:
            return
        r, c = p
        tile = self.selected_tile.get()
        if tile == TILE_HORSE:
            for rr, row in enumerate(self.grid):
                for cc, value in enumerate(row):
                    if value == TILE_HORSE:
                        self.grid[rr][cc] = TILE_GRASS
        self.grid[r][c] = tile
        self.solution = None
        self.draw()

    def on_right(self, event) -> None:
        p = self.event_to_cell(event)
        if p is None:
            return
        r, c = p
        cur = self.grid[r][c]
        nxt = TILE_ORDER[(TILE_ORDER.index(cur) + 1) % len(TILE_ORDER)] if cur in TILE_ORDER else TILE_GRASS
        if nxt == TILE_HORSE:
            for rr, row in enumerate(self.grid):
                for cc, value in enumerate(row):
                    if value == TILE_HORSE:
                        self.grid[rr][cc] = TILE_GRASS
        self.grid[r][c] = nxt
        self.solution = None
        self.draw()

    def draw(self) -> None:
        self.delete("all")
        if not self.grid:
            return
        size, ox, oy = self.cell_size_and_offset()
        for r, row in enumerate(self.grid):
            for c, tile in enumerate(row):
                x0, y0 = ox + c * size, oy + r * size
                x1, y1 = x0 + size, y0 + size
                p = (r, c)
                fill = COLORS.get(tile, "white")
                if self.solution and p in self.solution.inside and tile != TILE_HORSE:
                    fill = "#d6b84a"
                if self.solution and p in self.solution.boxes:
                    fill = "#b9b9b9"
                self.create_rectangle(x0, y0, x1, y1, fill=fill, outline="#4f9962")
                label = ""
                color = "white"
                if tile == TILE_HORSE:
                    label = "♞"
                elif tile == TILE_CHERRY:
                    label = "🍒"
                elif tile == TILE_APPLE:
                    label = "●"
                    color = "gold"
                elif tile == TILE_BEE:
                    label = "🐝"
                elif tile == TILE_PORTAL_A:
                    label = "P"
                    color = "violet"
                elif tile == TILE_PORTAL_B:
                    label = "Q"
                    color = "violet"
                elif self.solution and p in self.solution.boxes:
                    label = "B"
                    color = "#555"
                if label:
                    self.create_text((x0 + x1) / 2, (y0 + y1) / 2, text=label, fill=color, font=("Arial", max(8, int(size * 0.45)), "bold"))


class ScreenshotDialog(tk.Toplevel):
    def __init__(self, master, callback):
        super().__init__(master)
        self.title("Screenshot import")
        self.callback = callback
        self.image: Optional[tk.PhotoImage] = None
        self.path: Optional[str] = None
        self.rect = None
        self.start = None
        self.rows = tk.IntVar(value=20)
        self.cols = tk.IntVar(value=17)
        self.detected_budget: Optional[int] = None
        self.notes_var = tk.StringVar(value="Open a screenshot; auto-detection will try to find the grid, horse, walls, dimensions, and wall budget.")
        self.canvas = tk.Canvas(self, width=700, height=700, bg="#222")
        self.canvas.grid(row=0, column=0, columnspan=6, sticky="nsew")
        ttk.Button(self, text="Open image", command=self.open_image).grid(row=1, column=0)
        ttk.Button(self, text="Auto-detect + import", command=self.auto_detect).grid(row=1, column=1)
        ttk.Label(self, text="Rows").grid(row=1, column=2)
        ttk.Spinbox(self, from_=3, to=60, textvariable=self.rows, width=5).grid(row=1, column=3)
        ttk.Label(self, text="Cols").grid(row=1, column=4)
        ttk.Spinbox(self, from_=3, to=60, textvariable=self.cols, width=5).grid(row=1, column=5)
        ttk.Button(self, text="Classify current crop", command=self.classify_current_crop).grid(row=2, column=0, columnspan=6, sticky="ew")
        ttk.Label(self, textvariable=self.notes_var, wraplength=690).grid(row=3, column=0, columnspan=6, sticky="ew")
        self.canvas.bind("<ButtonPress-1>", self.begin_rect)
        self.canvas.bind("<B1-Motion>", self.drag_rect)
        self.grid_rowconfigure(0, weight=1)
        self.grid_columnconfigure(0, weight=1)
        self.open_image()

    def analyzer(self) -> Optional[ScreenshotAnalyzer]:
        if not self.image:
            return None
        return ScreenshotAnalyzer(self.image, self.path)

    def open_image(self) -> None:
        path = filedialog.askopenfilename(title="Choose screenshot", filetypes=[("Images", "*.png *.gif *.ppm *.pgm"), ("All files", "*.*")])
        if not path:
            return
        try:
            self.image = tk.PhotoImage(file=path)
        except tk.TclError as exc:
            messagebox.showerror("Unsupported image", f"Tk could not load this file. Try a PNG screenshot.\n\n{exc}")
            return
        self.path = path
        self.redraw_image()
        self.preview_detection()

    def redraw_image(self) -> None:
        self.canvas.delete("all")
        if not self.image:
            return
        self.canvas.config(scrollregion=(0, 0, self.image.width(), self.image.height()))
        self.canvas.create_image(0, 0, image=self.image, anchor="nw")
        w, h = self.image.width(), self.image.height()
        x0, y0, x1, y1 = int(w * 0.18), int(h * 0.13), int(w * 0.86), int(h * 0.82)
        self.rect = self.canvas.create_rectangle(x0, y0, x1, y1, outline="yellow", width=3)

    def set_rect(self, bbox: Tuple[int, int, int, int]) -> None:
        if self.rect:
            self.canvas.delete(self.rect)
        self.rect = self.canvas.create_rectangle(*bbox, outline="yellow", width=3)

    def preview_detection(self) -> None:
        analyzer = self.analyzer()
        if not analyzer:
            return
        analysis = analyzer.analyze()
        self.rows.set(analysis.rows)
        self.cols.set(analysis.cols)
        self.detected_budget = analysis.budget
        self.set_rect(analysis.bbox)
        budget_text = str(analysis.budget) if analysis.budget is not None else "not found"
        extras = " ".join(analysis.notes[:2])
        self.notes_var.set(f"Detected {analysis.rows} rows x {analysis.cols} cols; wall budget: {budget_text}. {extras}")

    def begin_rect(self, event) -> None:
        self.start = (event.x, event.y)
        if self.rect:
            self.canvas.delete(self.rect)
        self.rect = self.canvas.create_rectangle(event.x, event.y, event.x, event.y, outline="yellow", width=3)

    def drag_rect(self, event) -> None:
        if self.start and self.rect:
            self.canvas.coords(self.rect, self.start[0], self.start[1], event.x, event.y)

    def auto_detect(self) -> None:
        analyzer = self.analyzer()
        if not analyzer:
            return
        analysis = analyzer.analyze()
        self.rows.set(analysis.rows)
        self.cols.set(analysis.cols)
        self.detected_budget = analysis.budget
        self.set_rect(analysis.bbox)
        if analysis.ocr_text:
            print("OCR text:", analysis.ocr_text)
        if analysis.notes:
            self.notes_var.set(" ".join(analysis.notes))
        self.callback(analysis.grid, analysis.budget)
        self.destroy()

    def classify_current_crop(self) -> None:
        if not self.image or not self.rect:
            return
        coords = self.canvas.coords(self.rect)
        x0, x1 = sorted((int(coords[0]), int(coords[2])))
        y0, y1 = sorted((int(coords[1]), int(coords[3])))
        rows, cols = self.rows.get(), self.cols.get()
        if x1 <= x0 or y1 <= y0:
            messagebox.showerror("Bad crop", "Drag a rectangle around the grid first.")
            return
        analyzer = self.analyzer()
        if not analyzer:
            return
        bbox = (x0, y0, x1, y1)
        grid, notes = analyzer.classify_tiles(bbox, rows, cols)
        budget, ocr_text, ocr_notes = analyzer.detect_budget(bbox)
        if ocr_text:
            print("OCR text:", ocr_text)
        self.notes_var.set(" ".join(notes + ocr_notes) or "Imported current crop.")
        self.callback(grid, budget)
        self.destroy()


class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("enclose.horse solver")
        self.geometry("1100x780")
        self.rows_var = tk.IntVar(value=20)
        self.cols_var = tk.IntVar(value=17)
        self.budget_var = tk.IntVar(value=11)
        self.time_var = tk.DoubleVar(value=10.0)
        self.status_var = tk.StringVar(value="Click cells to edit. Right-click cycles tile types.")
        self.make_ui()

    def make_ui(self) -> None:
        left = ttk.Frame(self, padding=8)
        left.pack(side=tk.LEFT, fill=tk.Y)
        ttk.Label(left, text="Manual entry", font=("Arial", 12, "bold")).pack(anchor="w")
        for text, var in (("Rows", self.rows_var), ("Cols", self.cols_var), ("Walls/boxes", self.budget_var)):
            row = ttk.Frame(left)
            row.pack(fill=tk.X, pady=2)
            ttk.Label(row, text=text, width=12).pack(side=tk.LEFT)
            ttk.Spinbox(row, from_=1, to=80, textvariable=var, width=6).pack(side=tk.LEFT)
        row = ttk.Frame(left)
        row.pack(fill=tk.X, pady=2)
        ttk.Label(row, text="Search seconds", width=12).pack(side=tk.LEFT)
        ttk.Spinbox(row, from_=0.5, to=120, increment=0.5, textvariable=self.time_var, width=6).pack(side=tk.LEFT)
        ttk.Button(left, text="New blank grid", command=self.new_grid).pack(fill=tk.X, pady=4)
        ttk.Button(left, text="Screenshot popup", command=self.open_screenshot).pack(fill=tk.X, pady=4)
        ttk.Separator(left).pack(fill=tk.X, pady=8)
        ttk.Label(left, text="Paint tile").pack(anchor="w")
        self.board = BoardCanvas(self, self.rows_var, self.cols_var, bg="#166a35", highlightthickness=0)
        for tile in TILE_ORDER:
            ttk.Radiobutton(left, text=f"{TILE_LABEL[tile]}  {tile}", variable=self.board.selected_tile, value=tile).pack(anchor="w")
        ttk.Separator(left).pack(fill=tk.X, pady=8)
        ttk.Button(left, text="Solve", command=self.solve_async).pack(fill=tk.X, pady=4)
        ttk.Button(left, text="Copy text solution", command=self.copy_solution).pack(fill=tk.X, pady=4)
        ttk.Button(left, text="Load text grid", command=self.load_text_grid).pack(fill=tk.X, pady=4)
        ttk.Label(left, textvariable=self.status_var, wraplength=230).pack(anchor="w", pady=8)
        self.board.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=8, pady=8)
        self.output = tk.Text(self, width=42, wrap="none")
        self.output.pack(side=tk.RIGHT, fill=tk.Y)
        self.output.insert("end", "Legend:\n  # water/wall\n  H horse\n  B suggested box\n  * enclosed tile\n  c/a/b bonus tiles\n  p/q portal pair\n\n")

    def new_grid(self) -> None:
        self.board.reset_grid()

    def open_screenshot(self) -> None:
        ScreenshotDialog(self, self.import_screenshot_grid)

    def import_screenshot_grid(self, grid: List[List[str]], budget: Optional[int] = None) -> None:
        self.board.set_grid(grid)
        if budget is not None:
            self.budget_var.set(budget)
        self.status_var.set("Imported screenshot. Review the grid, correct any OCR/classification mistakes, then solve.")

    def solve_async(self) -> None:
        self.status_var.set("Solving...")
        self.output.delete("1.0", "end")
        grid = [list(row) for row in self.board.grid]
        budget = self.budget_var.get()
        limit = self.time_var.get()
        def worker():
            try:
                solver = EncloseSolver(grid, budget, limit)
                sol = solver.solve()
                text = solution_to_text(grid, sol)
                self.after(0, lambda: self.show_solution(sol, text))
            except Exception as exc:
                self.after(0, lambda: messagebox.showerror("Solve failed", str(exc)))
                self.after(0, lambda: self.status_var.set("Solve failed."))
        threading.Thread(target=worker, daemon=True).start()

    def show_solution(self, sol: Solution, text: str) -> None:
        self.board.solution = sol
        self.board.draw()
        self.output.delete("1.0", "end")
        self.output.insert("end", text)
        status = "Best solution so far (time limit reached)." if sol.timed_out else "Solved."
        if sol.escaped:
            status = "No complete enclosure found with this budget."
        self.status_var.set(status)

    def copy_solution(self) -> None:
        text = self.output.get("1.0", "end").strip()
        self.clipboard_clear()
        self.clipboard_append(text)
        self.status_var.set("Solution copied to clipboard.")

    def load_text_grid(self) -> None:
        win = tk.Toplevel(self)
        win.title("Paste text grid")
        text = tk.Text(win, width=60, height=25)
        text.pack(fill=tk.BOTH, expand=True)
        text.insert("end", "budget 11\n.....\n..H..\n.....\n")
        def load():
            try:
                grid, budget = parse_grid_text(text.get("1.0", "end"))
                if grid:
                    self.board.set_grid(grid)
                if budget:
                    self.budget_var.set(budget)
                win.destroy()
            except Exception as exc:
                messagebox.showerror("Could not parse grid", str(exc))
        ttk.Button(win, text="Load", command=load).pack(fill=tk.X)


def cli(argv: Sequence[str]) -> int:
    parser = argparse.ArgumentParser(description="Solve enclose.horse grids or launch a Tkinter UI.")
    parser.add_argument("--text", help="Path to a text grid. Use '-' for stdin. If omitted, launches the UI.")
    parser.add_argument("--screenshot", help="Path to a screenshot to auto-detect and solve without opening the UI.")
    parser.add_argument("--budget", type=int, help="Wall/box budget; overrides detected or parsed budget.")
    parser.add_argument("--time", type=float, default=10.0, help="Search time limit in seconds.")
    args = parser.parse_args(argv)
    if args.text and args.screenshot:
        parser.error("Use either --text or --screenshot, not both.")
    if args.screenshot:
        if importlib.util.find_spec("PIL") is None:
            raise RuntimeError("Screenshot CLI mode requires Pillow. Install it with: python -m pip install Pillow")
        from PIL import Image

        class PillowPhoto:
            def __init__(self, path: str):
                self.image = Image.open(path).convert("RGB")

            def width(self) -> int:
                return self.image.width

            def height(self) -> int:
                return self.image.height

            def get(self, x: int, y: int) -> Tuple[int, int, int]:
                return self.image.getpixel((int(x), int(y)))

        analysis = ScreenshotAnalyzer(PillowPhoto(args.screenshot), args.screenshot).analyze()
        budget = args.budget if args.budget is not None else analysis.budget
        if budget is None:
            raise RuntimeError("Could not OCR the wall budget; rerun with --budget.")
        print(f"Detected: {analysis.rows} rows x {analysis.cols} cols, budget {budget}, bbox {analysis.bbox}")
        if analysis.ocr_text:
            print(f"OCR: {analysis.ocr_text}")
        if analysis.notes:
            print("Notes: " + " ".join(analysis.notes))
        solver = EncloseSolver(analysis.grid, budget, args.time)
        sol = solver.solve()
        print(solution_to_text(analysis.grid, sol))
        return 0 if not sol.escaped else 2
    if not args.text:
        App().mainloop()
        return 0
    data = sys.stdin.read() if args.text == "-" else open(args.text, encoding="utf-8").read()
    grid, parsed_budget = parse_grid_text(data)
    budget = args.budget if args.budget is not None else parsed_budget
    solver = EncloseSolver(grid, budget, args.time)
    sol = solver.solve()
    print(solution_to_text(grid, sol))
    return 0 if not sol.escaped else 2


if __name__ == "__main__":
    raise SystemExit(cli(sys.argv[1:]))

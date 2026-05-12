# enclose.horse solver

This repository contains a single-file Tkinter solver for the web game
[enclose.horse](https://enclose.horse/).

## Run the UI

```bash
python enclose_horse_solver.py
```

The UI supports two ways to enter a puzzle:

- **Manual entry:** set the row/column count and wall budget, then click cells to paint
  the selected tile. Right-click a cell to cycle through tile types. Only one horse is
  allowed; painting a new horse moves it from the previous cell.
- **Screenshot popup:** choose a PNG/GIF/PPM screenshot. The popup now tries to
  auto-detect the board crop, row/column dimensions, walls/water, cherries, the horse,
  and the wall budget. It uses colour/grid analysis by default and uses the `tesseract`
  executable for OCR when it is installed. You can still drag a crop rectangle and
  adjust dimensions manually before importing if detection needs cleanup.

Click **Solve** to compute the best enclosure the search can prove within the selected
search time. Grey `B` cells are boxes to place, gold cells are the enclosed pasture, and
the text output provides a copyable grid.

## Optional screenshot OCR setup

Manual entry and command-line solving do not need third-party packages. For better
screenshot import:

```bash
python -m pip install Pillow
# Also install the Tesseract OCR executable from your OS/package manager.
# macOS: brew install tesseract
# Debian/Ubuntu: sudo apt-get install tesseract-ocr
```

Pillow lets the app crop/enlarge the wall counter before OCR; Tesseract reads the
`Walls: x/y` text so the wall budget can be filled automatically. Without Tesseract,
the app still detects the grid and tiles but asks you to verify the wall count.

## Command-line mode

```bash
python enclose_horse_solver.py --text puzzle.txt --budget 11 --time 30
python enclose_horse_solver.py --screenshot screenshot.png --time 30
```

Screenshot CLI mode prints the detected dimensions, OCR text, and solved grid. Use `--budget` if OCR cannot read the wall counter.

Text grids use this legend:

| Character | Meaning |
| --- | --- |
| `.` or `g` | grass |
| `#`, `w`, or `~` | permanent wall/water |
| `H` | horse |
| `c` | cherry |
| `a` | golden apple |
| `b` | bee swarm |
| `p` / `q` | paired portals |

Example:

```text
budget 4
#####
#...#
#.H.#
#...#
#####
```

## Solver notes

The solver models horse movement as four-directional only. Permanent walls/water and
placed boxes block movement. It maximizes the score of the connected component containing
the horse after boxes are placed, while ensuring that component does not touch the board
edge. If the time limit is reached, the best found solution is shown and clearly marked.
Increase the search time if you need proof of optimality on a large board.

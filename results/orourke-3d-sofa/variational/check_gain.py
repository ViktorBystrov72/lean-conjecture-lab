"""Check a small cube carried by the safe translation update alone."""

from fractions import Fraction as F
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from constraints import POSE_SCALE, generate, rotation

GRID = 8192
CELL = (1446, 8160, 4351)
CENTER = tuple(F(value, 65536) for value in (11571, 65287, 34811))
RADIUS = F(1, 2**19)


def knots(name):
    return [tuple(map(int, row.split())) for row in (HERE / name).read_text().splitlines()]


def minimum(row):
    return (sum(a*i + min(a, 0) for a, i in zip(row[:3], CELL)) + row[3]*GRID)


def old_position():
    old = knots("support-motion.txt")
    # Homogeneous interpolation at time 7/8 of segment 58.
    mixed = tuple(a+7*b for a, b in zip(old[58], old[59]))
    point = (-CENTER[0], *CENTER[1:])
    norm = sum(q*q for q in mixed[3:])
    return tuple(F(t, 8*POSE_SCALE) + sum(a*x for a, x in zip(row, point))/norm
                 for row, t in zip(rotation(mixed[3:]), mixed[:3]))


def main():
    if not all(F(i, GRID) <= x-RADIUS and x+RADIUS <= F(i+1, GRID)
               for i, x in zip(CELL, CENTER)):
        raise ArithmeticError("the witness extends outside its lattice cell")
    new = knots("safe-support-motion.txt")
    for clause in generate(new, 128, full_controls=True):
        if all(minimum(row) < 0 for row in clause):
            raise ArithmeticError("the new motion excluded the witness cell")

    x, y, _ = old_position()
    # Every entry in either rotation row has absolute value at most one.
    # Hence moving by RADIUS in each material coordinate moves x and y
    # by at most 3*RADIUS.
    if not (x+3*RADIUS < 0 and y-3*RADIUS > 1):
        raise ArithmeticError("the old motion failed to exclude the witness")
    print(f"Whole cell {CELL} passes the new motion.")
    print(f"A cube of volume {(2*RADIUS)**3} inside it violates both old inner walls.")


if __name__ == "__main__":
    main()

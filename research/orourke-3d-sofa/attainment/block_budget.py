"""Greedy block counts for the exact rotation lists from tunnel_budget.py.

Entry distances and partitions use fractions. We also check the transfer
and length bound with a rational upper bound on total center-list length.
"""

import argparse
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import tunnel_budget as tb


def entries(rotation):
    """The nine entries of a rotation matrix, as exact fractions."""
    return [rotation[i][j] for i in range(3) for j in range(3)]


def block_counts(rotations, labels, j):
    """The greedy number of blocks of the walk at the resolution j.

    The distance between two centres is the maximum entry distance of
    their rotation matrices, so a block has diameter at most the
    radius exactly when the spread of each of the nine entries is at
    most the radius.  The extremes of the block are therefore enough
    to test a new vertex.
    """
    radius = Fraction(1, 2 ** j)
    blocks = 0
    index = 0
    total = len(rotations)
    while index < total:
        blocks += 1
        label = labels[index]
        low = list(rotations[index])
        high = list(rotations[index])
        step = index + 1
        while step < total and labels[step] == label:
            candidate = rotations[step]
            if all(candidate[k] - low[k] <= radius and high[k] - candidate[k] <= radius
                   for k in range(9)):
                for k in range(9):
                    low[k] = min(low[k], candidate[k])
                    high[k] = max(high[k], candidate[k])
                step += 1
            else:
                break
        index = step
    return blocks


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("knots", type=Path)
    parser.add_argument("--levels", type=int, nargs="*", default=[4, 8, 16, 32, 64])
    parser.add_argument("--resolutions", type=int, nargs="*", default=[1, 2, 3, 4, 6, 8, 10, 12])
    arguments = parser.parse_args()
    knots = tb.read_knots(arguments.knots)
    print(f"knots {len(knots)}")
    for n in arguments.levels:
        cells, labels = tb.walk(knots, n)
        rotations = [tb.matrix(cell[1]) for cell in cells]
        lower, length = tb.length_interval(rotations)
        if length - lower > Fraction(1, 10**12):
            raise ValueError("length interval too wide")
        flat = [entries(m) for m in rotations]
        transfers = sum(1 for a, b in zip(labels, labels[1:]) if a != b)
        counts = [block_counts(flat, labels, j) for j in arguments.resolutions]
        pairs = " ".join(f"b{j}={c}" for j, c in zip(arguments.resolutions, counts))
        print(f"level {n:6d} vertices {len(cells):8d} transfers {transfers} "
              f"length {float(length):.9f} {pairs}")
        for j, count in zip(arguments.resolutions, counts):
            bound = transfers + 1 + length * Fraction(2 ** j)
            if count > bound:
                raise SystemExit(f"block count {count} exceeds the budget {float(bound)}")
    print("every block count respects the rotation budget")


if __name__ == "__main__":
    main()

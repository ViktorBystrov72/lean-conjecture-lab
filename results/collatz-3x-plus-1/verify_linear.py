"""Exact examples for linear synchronization.

--first uses one full period at a time, with time and space exponential
in the last time reached. Use small limits. --place only checks a short
given seed and uses arithmetic to move it. Neither needs a stopping test.
"""

from __future__ import annotations

from argparse import ArgumentParser
from fractions import Fraction
from itertools import accumulate
from typing import NamedTuple

from verify_sync import Label, labels, spans
from verify_tilt import branch


class Seed(NamedTuple):
    time: int
    start: int


class Placement(NamedTuple):
    start: int
    head: int
    label: Label


def first(n: int, limit: int) -> list[Seed | None]:
    """Earliest time, then least witness, in each class modulo the width."""
    if n < 1 or limit < 0:
        raise ValueError("need n >= 1 and limit >= 0")
    width = 1 << n
    answers = [None] * width
    # A successful block stays successful. No period boundary can occur
    # inside one block, and time t < n cannot accommodate the width.
    for t in range(n, limit+1):
        for lo, hi in spans(labels(t)):
            for x in range(lo, min(lo+width, hi-width+1)):
                r = x % width
                if answers[r] is None:
                    answers[r] = Seed(t, x)
        if all(answers):
            break
    return answers


def place(seed: int, t: int, width: int, lower: int,
          digits: int, modulus: int, residue: int) -> Placement:
    """Use the seed for width + modulus - 1 starts. Return a whole block."""
    if min(seed, t, lower, digits, residue) < 0 or min(width, modulus) < 1:
        raise ValueError("need nonnegative parameters and positive width and modulus")
    period = 1 << t
    size = width+modulus-1
    if size > period:
        raise ValueError("seed interval longer than one period")
    label = branch(t, 0, Label(0, seed))
    if any(branch(t, 0, Label(0, seed+i)) != label for i in range(1, size)):
        raise ValueError("seed does not synchronize the required interval")
    unit = 3**(t+2)
    head = 3**digits*period + lower//unit + 1
    base = head*unit
    aligned = base + (seed-base) % period
    x = aligned + (residue-aligned) % modulus
    return Placement(x, head, branch(t, 0, Label(0, x)))


DOWN = Fraction(1000001, 2000000)
UP = 1-DOWN


def delay(j: int) -> int:
    """2-adic order of 3**j - 1, with the finite convention at zero."""
    if j < 0:
        raise ValueError("negative gap")
    return 2 if j == 0 else 1 if j % 2 else 1 + (j & -j).bit_length()


def distances(horizon: int) -> list[Fraction]:
    """F(0), ..., F(G+1), including the zero last slope."""
    if horizon < 0:
        raise ValueError("negative horizon")
    slope = [Fraction(0)] * (horizon+1)
    for j in reversed(range(horizon)):
        toll = 2+4*(delay(j)+delay(j+2))
        slope[j] = (toll+UP*slope[j+1])/DOWN
    return list(accumulate(slope, initial=Fraction(0)))


def score(table: list[Fraction], row: Label, pivot: Label) -> Fraction:
    gap = pivot.odd-row.odd
    if gap == 0:
        return Fraction(0)
    if not 0 < gap < len(table):
        raise ValueError("gap outside table")
    diff = 3**gap*row.endpoint-pivot.endpoint
    credit = delay(gap)
    while diff % (1 << credit):
        credit -= 1
    return table[gap]+4*credit


def decrease(table: list[Fraction], row: Label, pivot: Label) -> Fraction:
    """Initial score minus the mean after one shared digit at a strict maximum."""
    if not 0 < pivot.odd-row.odd <= len(table)-2:
        raise ValueError("need a positive gap at most the horizon")
    drop = score(table, row, pivot)
    for bit in (0, 1):
        top = branch(1, bit, pivot)
        weight = DOWN if top.odd == pivot.odd else UP
        drop -= weight*score(table, branch(1, bit, row), top)
    return drop


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--first", type=int, nargs=2, metavar=("N", "LIMIT"))
    mode.add_argument("--place", type=int, nargs=7,
                      metavar=("SEED", "TIME", "WIDTH", "LOWER", "DIGITS", "MOD", "RES"))
    mode.add_argument("--decrease", type=int, nargs=5, metavar=("G", "A", "X", "B", "Y"))
    args = parser.parse_args()
    try:
        if args.first:
            for r, witness in enumerate(first(*args.first)):
                print(r, witness or "pending")
        elif args.place:
            print(place(*args.place))
        else:
            g, a, x, b, y = args.decrease
            print(decrease(distances(g), Label(a, x), Label(b, y)))
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()

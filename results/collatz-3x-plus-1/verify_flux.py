"""Certify finite upper bounds on the escape rate in flux.md.

All comparisons are integral. The default 84-bit enclosure rounds
each nonnegative term outwards, so its endpoints are rational.
"""

from __future__ import annotations

from argparse import ArgumentParser
from fractions import Fraction
from typing import Iterator, NamedTuple


class Path(NamedTuple):
    start: int
    steps: int
    three: int  # 3 raised to the number of odd inputs


class Exit(NamedTuple):
    last: int
    champion: Path
    size: int
    least: int

    def extra(self) -> Fraction:
        y = (3 * self.last + 1) // 2
        _, time, three = self.champion
        four = 1 << (2 * time)
        return Fraction(three * three - four, four * y * (y + 1))


def paths(bound: int, last: int) -> Iterator[Path]:
    """Traverse one first-exit tree. Count the last odd step too."""
    if last < 1 or last > bound or last % 2 == 0 or 3 * last <= 2 * bound:
        raise ValueError("last must be an outgoing vertex")
    stack = [Path(last, 1, 3)]
    while stack:
        path = stack.pop()
        yield path
        x, time, three = path
        if 2 * x <= bound:
            stack.append(Path(2 * x, time + 1, three))
        if x % 3 == 2:
            stack.append(Path((2 * x - 1) // 3, time + 1, 3 * three))


def exits(bound: int) -> Iterator[Exit]:
    if bound < 0:
        raise ValueError("bound must be nonnegative")
    first = (2 * bound // 3 + 1) | 1
    for last in range(first, bound + 1, 2):
        size = 0
        least = last
        best = Path(last, 1, 3)
        for path in paths(bound, last):
            size += 1
            least = min(least, path.start)
            # Compare slopes, then choose the smaller start on a tie.
            left = path.three << best.steps
            right = best.three << path.steps
            if left > right or (left == right and path.start < best.start):
                best = path
        yield Exit(last, best, size, least)


class Result(NamedTuple):
    trees: int
    vertices: int
    lower: Fraction
    upper: Fraction
    crest: Fraction
    source: int
    target: int
    least: int


def evaluate(bound: int, bits: int | None = None) -> Result:
    """Enclose the optimum for this box. Only the upper end bounds the rate."""
    if bound < 0 or (bits is not None and bits < 0):
        raise ValueError("bound and precision must be nonnegative")
    lo = hi = Fraction(1, bound + 1)
    trees = vertices = 0
    source = target = least = bound + 1
    crest = Fraction(1, (bound + 1) * (bound + 2))
    if bits is not None:
        scale = 1 << bits
        lo = scale // (bound + 1)
        hi = -(-scale // (bound + 1))
    for exit_path in exits(bound):
        trees += 1
        vertices += exit_path.size
        least = min(least, exit_path.least)
        term = exit_path.extra()
        y = (3 * exit_path.last + 1) // 2
        mass = term + Fraction(1, y * (y + 1))
        if mass > crest:
            crest = mass
            source = exit_path.champion.start
            target = y
        if bits is None:
            lo += term
            hi = lo
        else:
            num = term.numerator << bits
            lo += num // term.denominator
            hi += -(-num // term.denominator)
    if bits is not None:
        lo, hi = Fraction(lo, scale), Fraction(hi, scale)
    return Result(trees, vertices, lo, hi, crest, source, target, least)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bounds", type=int, nargs="+", help="nonnegative box sizes")
    precision = parser.add_mutually_exclusive_group()
    precision.add_argument("--bits", type=int, default=84, help="fractional binary digits")
    precision.add_argument("--exact", action="store_true", help="exact sum for small boxes")
    args = parser.parse_args()
    if min(args.bounds) < 0 or args.bits < 0:
        parser.error("bounds and precision must be nonnegative")
    print("bound trees vertices lower_optimum upper_optimum crest source target least")
    for bound in args.bounds:
        print(bound, *evaluate(bound, None if args.exact else args.bits), flush=True)


if __name__ == "__main__":
    main()

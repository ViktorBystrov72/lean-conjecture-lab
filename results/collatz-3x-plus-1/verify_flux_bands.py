"""Certify intervals where the least crossing start is the unique winner.

For each start through --limit, stop at the first positive-time return
to or below the start. This program reports failure if the step budget
runs out or if a competitor cannot be excluded. See flux.md.
"""

from __future__ import annotations

from argparse import ArgumentParser
from fractions import Fraction
from math import isqrt
from typing import Iterator, NamedTuple


class Point(NamedTuple):
    value: int
    time: int
    three: int

    def mass(self) -> Fraction:
        return Fraction(self.three**2, 4**self.time * self.value * (self.value + 1))

    def last_rival(self) -> int:
        """Largest z satisfying z(z+1) <= 1/mass."""
        y, t, q = self
        n = (y * (y + 1) << (2 * t)) // (q * q)
        return (isqrt(1 + 4 * n) - 1) // 2


def peak(start: int, steps: int) -> Point:
    """Highest state before the first return, breaking ties by time."""
    if start <= 0 or steps <= 0:
        raise ValueError("start and step budget must be positive")
    y, high, time, odds, high_odds = start, start, 0, 0, 0
    for i in range(1, steps + 1):
        if y % 2:
            y = (3 * y + 1) // 2
            odds += 1
        else:
            y //= 2
        if y <= start:
            return Point(high, time, 3**high_odds)
        if y > high:
            high, time, high_odds = y, i, odds
    raise RuntimeError(f"start {start} needs more than {steps} steps")


class Band(NamedTuple):
    lower: int
    source: int
    top: Point

    def crossings(self) -> Iterator[tuple[int, Point]]:
        """Yield lower endpoint and crossing point on successive half-open pieces."""
        low, y, q = self.lower, self.source, 1
        for i in range(self.top.time + 1):
            if low < y:
                yield low, Point(y, i, q)
                low = y
            if y % 2:
                y = (3 * y + 1) // 2
                q *= 3
            else:
                y //= 2

    def check_rivals(self, steps: int) -> None:
        for z in range(self.source + 1, self.top.last_rival() + 1):
            if peak(z, steps).value > self.lower:
                raise RuntimeError(f"cannot exclude {z} at cutoff {self.lower}")


def bands(limit: int, steps: int = 2000) -> Iterator[Band]:
    """Every smaller start has returned at or below the previous maximum."""
    if limit <= 0 or steps <= 0:
        raise ValueError("limit and step budget must be positive")
    lower = 0
    for start in range(1, limit + 1):
        top = peak(start, steps)
        if top.value > lower:
            band = Band(lower, start, top)
            band.check_rivals(steps)
            yield band
            lower = top.value


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, required=True, help="largest start to scan")
    parser.add_argument("--steps", type=int, default=2000, help="maximum return time")
    parser.add_argument("--pieces", action="store_true", help="print each exact crest")
    args = parser.parse_args()
    if args.limit <= 0 or args.steps <= 0:
        parser.error("limit and step budget must be positive")
    if args.pieces:
        print("first_cutoff past_last_cutoff source time crest")
    else:
        print("first_cutoff past_last_cutoff source peak_time last_rival")
    try:
        for band in bands(args.limit, args.steps):
            if args.pieces:
                for low, point in band.crossings():
                    print(low, point.value, band.source, point.time, point.mass())
            else:
                print(band.lower, band.top.value, band.source, band.top.time,
                      band.top.last_rival(), flush=True)
    except RuntimeError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()

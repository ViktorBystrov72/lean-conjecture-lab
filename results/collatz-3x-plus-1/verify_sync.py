"""Exact small-scale samples for the synchronization bounds.

Each level reuses the preceding one. Time and memory are O(2**t) for
one width, so use small t. No stopping-time assumption is involved.
"""

from __future__ import annotations

from argparse import ArgumentParser
from itertools import groupby
from typing import Iterator, NamedTuple


class Label(NamedTuple):
    odd: int
    endpoint: int


class Sample(NamedTuple):
    failures: int
    size: int
    first_success: int | None


def labels(t: int) -> list[Label]:
    """Return (u_t, T^t) for 0 <= x < 2**t. Zero represents one residue."""
    if t < 0:
        raise ValueError("negative time")
    row = [Label(0, 0)]
    powers = [1]
    for _ in range(t):
        nxt = []
        for z, even in enumerate(row):
            # T(2z+1) = 3z+2 can exceed the preceding period.
            q, r = divmod(3*z+2, len(row))
            k, y = row[r]
            nxt.extend((even, Label(k+1, y+q*powers[k])))
        row = nxt
        powers.append(3*powers[-1])
    return row


def spans(row: list[Label]) -> Iterator[tuple[int, int]]:
    """Half-open maximal runs. No run can cross a period boundary."""
    lo = 0
    for _, run in groupby(row):
        hi = lo + sum(1 for _ in run)
        yield lo, hi
        lo = hi


def sample(row: list[Label], width: int, bits: int = 0, residue: int = 0) -> Sample:
    """Count failures among x = residue modulo 2**bits, in one period."""
    if width < 1 or not 0 <= bits < len(row).bit_length() or not 0 <= residue < 1 << bits:
        raise ValueError("invalid width, bit count or residue")
    stride = 1 << bits
    size = len(row) // stride
    successes = 0
    first = None
    for lo, hi in spans(row):
        start = lo + (residue-lo) % stride
        last = hi-width
        if start <= last:
            if first is None:
                first = start
            successes += 1 + (last-start)//stride
    return Sample(size-successes, size, first)


def interval(row: list[Label], width: int, start: int, size: int) -> tuple[int, int]:
    """Lower and upper counts for failure of the joint event on an interval.

    The lower count is exactly the number of blocks that missed the deadline.
    Add potentially small starts only where the infinite-readings argument
    does not apply, counting each start at most once.
    """
    if start < 0 or size < 1 or width < 1 or not row:
        raise ValueError("invalid interval, width or period")
    period = len(row)
    high = 9*period

    def count(bound: int, lo: int, hi: int) -> int:
        q, r = divmod(bound, period)
        return q*(hi-lo) + max(0, min(r, hi)-lo)

    end = start+size
    mid = min(end, max(start, high))
    met = guaranteed = 0
    for lo, hi in spans(row):
        stop = hi-width+1
        if stop > lo:
            right = count(end, lo, stop)
            met += right - count(start, lo, stop)
            guaranteed += right - count(mid, lo, stop)
    return size-met, size-guaranteed


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--time", type=int, required=True)
    parser.add_argument("--class", type=int, nargs=2, dest="prefix",
                        metavar=("BITS", "RESIDUE"), default=(0, 0))
    parser.add_argument("widths", type=int, nargs="+")
    args = parser.parse_args()
    try:
        row = labels(args.time)
        for width in args.widths:
            print(width, sample(row, width, *args.prefix))
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()

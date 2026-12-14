"""Enumerate the record returns from markers.md for 2 <= p <= --limit.

This is an independent finite computation with integer arithmetic.
The closing divisions allow an odd deletion. A witness need not
be a cycle of the ordinary Collatz map.
"""

from argparse import ArgumentParser
from typing import Iterator, NamedTuple


class Return(NamedTuple):
    x: int
    k: int
    y: int
    deletions: int
    minimum: int


def records(limit: int) -> Iterator[tuple[int, int]]:
    """Find strict minima of 2**p / 3**u above one, starting at (1, 0)."""
    u, three = 0, 1
    best_p, best_three = 1, 1
    for p in range(2, limit + 1):
        while 3 * three < 1 << p:
            three *= 3
            u += 1
        if best_three << p < three << best_p:
            best_p, best_three = p, three
            yield p, u


def minima(p: int, u: int) -> range:
    """All positive odd m satisfying both bounds of MarkerBand."""
    two = 1 << p
    gap = two - 3**u
    if gap <= 0:
        raise ValueError("the pair must satisfy 3**u < 2**p")
    low = (two - 1) // (2 * gap)
    high = (u * two - gap - 1) // (3 * gap)
    return range(low | 1, high + 1, 2)


def step(x: int) -> int:
    return (3 * x + 1) // 2 if x & 1 else x // 2


def arrives(x: int, m: int, steps: int, rises: int) -> bool:
    """Check the prefix from x to the first visit to m."""
    for _ in range(steps):
        if x <= m:
            return False
        rises -= x & 1
        x = step(x)
    return x == m and rises == 0


def returns(p: int, u: int) -> Iterator[Return]:
    """Enumerate all witnesses at a record pair. Simplicity permits early exits."""
    for m in minima(p, u):
        y = m
        odd = 0
        # j counts shortcut steps from the minimum to the high endpoint.
        for j in range(1, p - 2):
            odd += y & 1
            y = step(y)
            if y <= m or odd > u:
                break
            if y % 2 == 0 or y <= 8 * m:
                continue
            last = min(p - u, p - j, (y // m).bit_length() - 1)
            for length in range(3, last + 1):
                x = y >> length
                if x % 2 == 0 or 3 * y + 1 >= (3 * x + 1) << length:
                    continue
                # Since y is odd, y > x * 2**length automatically.
                k = p - length
                if arrives(x, m, k - j, u - odd):
                    yield Return(x, k, y, length, m)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=5000, help="maximum binary length")
    args = parser.parse_args()
    if args.limit < 2:
        parser.error("--limit must be at least two")
    print("p u minima returns")
    for p, u in records(args.limit):
        print(p, u, len(minima(p, u)), list(returns(p, u)), flush=True)


if __name__ == "__main__":
    main()

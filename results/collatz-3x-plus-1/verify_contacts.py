"""Exact comparisons of shortcut paths at a common target.

A class passes when its slope is maximal at the given odd budget and
its source is smallest among the ties. All arithmetic is integral.
"""

from __future__ import annotations

from argparse import ArgumentParser
from functools import lru_cache
from typing import Iterator, NamedTuple


class Path(NamedTuple):
    source: int
    time: int
    odds: int


class Row(NamedTuple):
    time: int
    extra: int
    candidates: int
    steeper: int
    tie: int
    passed: int


def walk(x: int, t: int) -> tuple[int, int]:
    j = 0
    for _ in range(t):
        if x & 1:
            j += 1
            x = 3 * x + 1
        x //= 2
    return x, j


def candidates(t: int) -> Iterator[tuple[int, int, int]]:
    """Yield r, T^t(r), u_t(r) with every nonempty prefix slope above one."""
    if t < 0:
        raise ValueError("negative time")
    stack = [(0, 0, 0, 0)]
    while stack:
        k, x, y, j = stack.pop()
        if k == t:
            yield x, y, j
            continue
        for r, v in ((x, y), (x + (1 << k), y + 3**j)):
            i = j + (v & 1)
            if 3**i > 2 << k:
                stack.append((k + 1, r, (3 * v + 1 if v & 1 else v) // 2, i))


@lru_cache(maxsize=None)
def limits(t: int, j: int, h: int) -> tuple[int, ...]:
    """Last time s for which 3^i/2^s >= 3^j/2^t at each odd count i."""
    return tuple(((3**i << t) // 3**j).bit_length() - 1 for i in range(j + h + 1))


def competitor(x: int, y: int, t: int, j: int, h: int) -> Path | None:
    """Return a strict improvement first, then a smaller tied source if any."""
    cap = limits(t, j, h)
    budget = j + h
    # One odd input costs at least one step, so this limits the even inputs.
    slack = cap[budget] - budget
    stack = [(y, 0, 0)]
    tied = None
    while stack:
        z, s, i = stack.pop()
        if s <= cap[i]:
            if (s, i) != (t, j):
                return Path(z, s, i)
            if z < x:
                tied = Path(z, s, i)
        if i == budget or not z % 3:
            continue
        # In reverse, take g-1 even inputs followed by one odd input.
        # The inverse odd step is integral iff 2^g * z = 1 mod 3.
        first = 1 if z % 3 == 2 else 2
        for g in range(first, slack - (s - i) + 2, 2):
            stack.append((((z << g) - 1) // 3, s + g, i + 1))
    return tied


def rows(t: int, extra: int) -> Iterator[Row]:
    """Count only the classes surviving the prefix slope test.

    A strict improvement persists at every lift. A tie may become
    irrelevant if a strict improvement appears at a larger budget.
    """
    if extra < 0:
        raise ValueError("negative allowance")
    live = list(candidates(t))
    total = len(live)
    for h in range(extra + 1):
        remain = []
        ties = 0
        period = 3**h << t
        for r, v, j in live:
            # Test one positive representative per residue.
            witness = competitor(period + r, 3**(j + h) + v, t, j, h)
            if witness is not None:
                if witness.time != t or witness.odds != j:
                    continue
                ties += 1
            remain.append((r, v, j))
        yield Row(t, h, total, total - len(remain), ties, len(remain) - ties)
        if h != extra:
            live = [(r + a * period, v + a * 3**(j + h), j)
                    for r, v, j in remain for a in range(3)]
            total *= 3


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("times", nargs="+", type=int)
    parser.add_argument("--extra", type=int, default=4)
    args = parser.parse_args()
    if min(args.times + [args.extra]) < 0:
        parser.error("time and allowance must be nonnegative")
    print(*Row._fields)
    for t in args.times:
        for row in rows(t, args.extra):
            print(*row, flush=True)


if __name__ == "__main__":
    main()

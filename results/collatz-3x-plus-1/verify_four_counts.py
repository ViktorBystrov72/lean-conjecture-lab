"""Count the two anchor covers independently by joining half-words.

A word of d gaps with t divisions has an integer intercept c satisfying
2^t * last = 3^d * first + c. This script finds its odd anchor residue
from the whole intercept, without lifting a single bit or trit at a time.
Only the C++ search checks arrival at one for the resulting candidates.
"""

from __future__ import annotations

from bisect import bisect_left
from collections import defaultdict
from functools import lru_cache
from typing import Iterator, NamedTuple

FLOOR = 1 << 71
CAP = 1 << 77
UNITS = 1 << 20
SCALE = 10**12


class Word(NamedTuple):
    t: int
    c: int
    cap: int


@lru_cache(None)
def ceiling(back: bool, d: int, t: int) -> int:
    """An outward rounding of the necessary ceiling in the C++ search."""
    a, b = (2**t, 3**d) if back else (3**d, 2**t)
    if a * (SCALE + 1) < b * SCALE or a * SCALE > 4 * b * (SCALE + 1):
        return 0
    return min(CAP, (1 - (-b * UNITS // a)) * (CAP // UNITS))


def words(back: bool, length: int, offset: int = 0, elapsed: int = 0) -> Iterator[Word]:
    """Intercept of each half-word, testing ratios in full-word coordinates."""
    def walk(i: int, t: int, c: int, cap: int) -> Iterator[Word]:
        if i == length:
            yield Word(t, c, cap)
            return
        for g in (1, 2):
            upper = min(cap, ceiling(back, i+1+offset, t+g+elapsed))
            if upper:
                nxt = 2**g * c + 3**i if back else 3*c + 2**t
                yield from walk(i+1, t+g, nxt, upper)

    yield from walk(0, 0, 0, CAP)


def edge(back: bool, d: int, w: Word) -> tuple[int, int, int, int]:
    """Anchor, endpoint and both strides for a single complete word."""
    a, b = 3**d, 2**w.t
    if back:
        anchor = w.c * pow(b, -1, a) % a
        if anchor % 2 == 0:
            anchor += a
        other, rem = divmod(b*anchor - w.c, a)
        dx, dy = 2*a, 2*b
    else:
        anchor = (b - w.c) * pow(a, -1, 2*b) % (2*b)
        other, rem = divmod(a*anchor + w.c, b)
        dx, dy = 2*b, 2*a
    assert rem == 0 and anchor % 2 == other % 2 == 1 and 0 < anchor < dx
    return anchor, other, dx, dy


def below(bound: int, period: int, offsets: list[int]) -> int:
    """Signed periodic prefix count. Differences also work across zero."""
    q, r = divmod(bound, period)
    return q*len(offsets) + bisect_left(offsets, r)


def joined(back: bool, left: int = 24, right: int = 23) -> tuple[int, int]:
    """Return the number of legal words and the number of anchor tests."""
    groups = defaultdict(list)
    for w in words(back, left):
        groups[w.t].append(w)
    paths = tests = 0
    for elapsed, starts in groups.items():
        # At the join, the intermediate odd value is y + 2*s*j.
        # For a right half with residue r mod 2P, solve
        # j + s^(-1)*(y-1)/2 = s^(-1)*(r-1)/2 mod P.
        s = 2**elapsed if back else 3**left
        rows = defaultdict(list)
        for w in words(back, right, left, elapsed):
            r, _, step, _ = edge(back, right, w)
            period = step // 2
            offsets = rows[period, w.cap]
            offsets.append((r//2) * pow(s, -1, period) % period)
        data = []
        for (period, cap), offsets in rows.items():
            offsets.sort()
            paths += len(starts)*len(offsets)
            data.append((period, cap, pow(s, -1, period), offsets))
        for w in starts:
            x, y, dx, dy = edge(back, left, w)
            assert dy == 2*s
            lo = -((x-FLOOR)//dx)
            for period, cap, inv, offsets in data:
                hi = -((x-min(w.cap, cap))//dx)
                bias = (y//2) * inv % period
                tests += below(hi+bias, period, offsets) - below(lo+bias, period, offsets)
    return paths, tests


if __name__ == "__main__":
    for reverse in (False, True):
        print("backward" if reverse else "forward", *joined(reverse), flush=True)

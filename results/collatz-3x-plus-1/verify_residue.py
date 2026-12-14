"""Exact odd-count updates and a finite check of the backward-offset bounds."""

from __future__ import annotations

from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
from typing import Iterator, NamedTuple

from verify_delay import Clock, Cycle, check


class Query(NamedTuple):
    guess: int
    shortcuts: int
    odd: int
    endpoint: int


class Pending(NamedTuple):
    lower_count: int
    next_slot: int


def slot(x: int, d: int) -> int:
    """First s with 2**s >= x * 3**d. Includes x=1, d=0."""
    check(x, d)
    return (x * 3**d - 1).bit_length()


@lru_cache(maxsize=2048)
def _block(k: int, r: int) -> tuple[int, int]:
    y, d = r, 0
    for _ in range(k):
        if y % 2:
            y = 3 * y + 1
            d += 1
        y //= 2
    return y, d


def prefix(x: int, s: int) -> tuple[int, int]:
    """Return T**s(x) and u_s(x), skipping blocks by the affine lift."""
    check(x, s)
    odd = 0
    while s:
        k = min(s, 10)
        q, r = divmod(x, 1 << k)
        y, d = _block(k, r)
        x = 3**d * q + y
        odd += d
        s -= k
    return x, odd


def queries(x: int, budget: int) -> Iterator[Query]:
    """Extend the previous prefix only as far as the next requested slot."""
    check(x, budget)
    y, elapsed, d = x, 0, 0
    while True:
        t = slot(x, d)
        if t > budget:
            return
        y, new = prefix(y, t - elapsed)
        yield Query(d, t, d + new, y)
        if new == 0:
            return
        d += new
        elapsed = t


def from_later_visit(x: int, s: int) -> Clock:
    """Recover the first clock from an arbitrary shortcut visit to 1."""
    y, r = prefix(x, s)
    if y != 1:
        raise ValueError("the supplied time is not a shortcut visit to 1")

    # Find the first j with x * 3**j * 4**r <= 2**s * 4**j.
    lo, hi = 0, r
    while lo < hi:
        mid = (lo + hi) // 2
        if (x * 3**mid) << (2 * r) <= 1 << (s + 2 * mid):
            hi = mid
        else:
            lo = mid + 1
    # The true count lies in [lo, lo + 2].
    for d in (lo, lo + 1):
        t = slot(x, d)
        if prefix(x, t)[1] <= d:
            return Clock(t, d)
    return Clock(slot(x, lo + 2), lo + 2)


def _cycle(x: int, t: int) -> Cycle:
    """Recover a repeated shortcut input and its period in ordinary steps.

    Cycle.entry dates the first appearance of this vertex among the shortcut
    inputs, in ordinary time. The ordinary orbit may enter the cycle earlier.
    """
    seen = {}
    elapsed = 0
    for _ in range(t):
        if x <= 2:
            raise AssertionError("a nontrivial cycle cannot visit 1 or 2")
        if x in seen:
            return Cycle(x, seen[x], elapsed - seen[x])
        seen[x] = elapsed
        if x % 2:
            x = 3 * x + 1
            elapsed += 1
        x //= 2
        elapsed += 1
    raise AssertionError("a failed first fixed point requires a repeated input")


def solve(x: int, budget: int) -> Clock | Cycle | Pending:
    """A budget counts shortcut steps. A pending answer leaves escape open."""
    lower = 0
    for q in queries(x, budget):
        if q.odd == q.guess:
            if q.endpoint == 1:
                return Clock(q.shortcuts, q.odd)
            return _cycle(x, q.shortcuts)
        lower = q.odd
    return Pending(lower, slot(x, lower))


def upper_sum(k: int, n: int = 2, d: int = 1) -> int:
    """Sum the rounded potentials on the two inverse branches."""
    if k == 0:
        return 1350000 * d // (n + 2 * d) + 1
    return (upper_sum(k - 1, 2 * n, d)
            + upper_sum(k - 1, max(6 * d, 2 * n - d), 3 * d))


def last_shadow(bits: int, limit: int) -> tuple[int, int]:
    """Maximize the initial run above 2, using real shortcut parities.

    Each item stores an actual endpoint y + m*q and an auxiliary value a/p.
    Split on q mod 2. A return to 2 or below certifies a whole subtree.
    Only odd sources are needed. An unfinished leaf raises an exception.
    """
    if not 1 <= bits <= limit:
        raise ValueError("require 1 <= bits <= limit")
    stack = [(1, 2, 3, 7, 2)]
    latest = (0, 0)
    while stack:
        r, y, m, a, p = stack.pop()
        k = p.bit_length() - 1
        if a <= 2 * p:
            latest = max(latest, (k, -r))
        elif k >= limit:
            raise ValueError(f"unresolved auxiliary value at {r}")
        elif k < bits:
            for b in (0, 1):
                v = y + b * m
                z = v % 2
                scale = 1 + 2 * z
                stack.append((r + b * p, (scale * v + z) // 2, m * scale,
                              scale * a + z * p, 2 * p))
        else:
            while a > 2 * p:
                if k == limit:
                    raise ValueError(f"unresolved auxiliary value at {r}")
                if y % 2:
                    y = 3 * y + 1
                    a = 3 * a + p
                y //= 2
                p *= 2
                k += 1
            latest = max(latest, (k, -r))
    return latest[0], -latest[1]


def tables() -> None:
    upper = upper_sum(17)
    time, arg = last_shadow(21, 256)
    print(f"rounded sum at 17 = {upper} / {100000 * 2**17}")
    print(f"latest auxiliary return = {time} at {arg}")
    maximum, peak = Fraction(), 0
    for x in range(1, 16384):
        c = solve(x, 174)
        if not isinstance(c, Clock):
            raise AssertionError((x, c))
        r = c.residue(x)
        if r > maximum:
            maximum, peak = r, x
    print(f"maximum small residue = {maximum} at {peak}")
    if upper > 85300 * 2**17 or maximum > Fraction(251, 200):
        raise AssertionError("the numerical bounds failed")


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("starts", nargs="*", type=int)
    parser.add_argument("--budget", type=int, default=10000)
    parser.add_argument("--tables", action="store_true")
    args = parser.parse_args()
    if args.tables:
        tables()
    for x in args.starts:
        print(f"start {x}")
        for q in queries(x, args.budget):
            print(q)
        answer = solve(x, args.budget)
        if isinstance(answer, Clock):
            print(f"first ordinary visit {answer.time}, residue {answer.residue(x)}")
        else:
            print(answer)


if __name__ == "__main__":
    main()

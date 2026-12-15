"""Classify finite prefixes of the Collatz palindrome-length sequence."""

from __future__ import annotations

from argparse import ArgumentParser
from functools import lru_cache
from typing import Iterator, NamedTuple

from verify_delay import Clock, Cycle, check
from verify_joint import ternary
from verify_residue import _cycle


def _scaled(a: int, r: int, b: int, s: int) -> int:
    """Compare a*2**r and b*2**s without shifting by the common exponent."""
    if not a or not b:
        return (a > b) - (a < b)
    d = (a.bit_length() + r) - (b.bit_length() + s)
    if d:
        return 1 if d > 0 else -1
    if r > s:
        a <<= r - s
    else:
        b <<= s - r
    return (a > b) - (a < b)


@lru_cache(maxsize=4096)
def _enclose(d: int, bits: int) -> tuple[int, int, int]:
    """Return lo, hi, s such that lo*2**s <= 3**d <= hi*2**s."""
    lo = hi = 1
    s = 0
    for digit in bin(d)[2:]:
        factor = 3 if digit == "1" else 1
        lo, hi = factor * lo * lo, factor * hi * hi
        cut = max(0, hi.bit_length() - bits)
        lo, hi = lo >> cut, -(-hi >> cut)
        s = 2*s + cut
    return lo, hi, s


def compare(a: int, r: int, b: int, d: int) -> int:
    """Sign of a*2**r - b*3**d. Increase precision until the sign is certain."""
    if min(a, b) < 1 or min(r, d) < 0:
        raise ValueError("positive coefficients and nonnegative powers required")
    if d < 2048:
        return _scaled(a, r, b*3**d, 0)
    bits = max(64, d.bit_length() + 16)
    while True:
        lo, hi, s = _enclose(d, bits)
        sign = _scaled(a, r, b*lo, s)
        if lo == hi or sign < 0:
            return sign
        if _scaled(a, r, b*hi, s) > 0:
            return 1
        bits *= 2


def records() -> Iterator[tuple[int, int]]:
    """Consecutive positive records via the two bounding fractions."""
    q, v, b, d = 1, 0, 1, 1
    yield q, v
    while True:
        if compare(1, q+b, 1, v+d) > 0:
            q, v = q+b, v+d
            yield q, v
        else:
            b, d = q+b, v+d


class Schedule(NamedTuple):
    n: int
    pairs: tuple[tuple[int, int], ...]

    def shift(self, x: int) -> int:
        if not 1 <= x <= self.n:
            raise ValueError("start outside schedule")
        (q, _), (p, u) = self.pairs[-2:]
        h = ternary(x)
        left, right = 0, p
        while right > left + 1:
            mid = (left + right) // 2
            r = (mid*q) % p
            if compare(x, r, 1, h+1+r*u//p) < 0:
                left = mid
            else:
                right = mid
        return (left*q) % p

    def pick(self, t: int) -> int:
        p, u = self.pairs[-1]
        if not 1 <= t <= p:
            raise ValueError("terminal index outside schedule")
        limit = t*u % p
        # The first qualifying length must itself be a record.
        return next(k for k, _ in self.pairs if k*u % p <= limit)


@lru_cache(maxsize=256)
def schedule(n: int) -> Schedule:
    """Include one record after the first that is near for 2*n+1."""
    if n < 1:
        raise ValueError("require a positive range")
    m = 3*(2*n+1)
    pairs = []
    stream = records()
    for q, v in stream:
        pairs.append((q, v))
        if compare(m, q, m+1, v) <= 0:
            pairs.append(next(stream))
            return Schedule(n, tuple(pairs))
    raise AssertionError("records are unbounded")


class Jump(NamedTuple):
    p: int
    w: int
    j: int
    k: int
    y: int
    odd: int


def scan(x: int, budget: int, plan: Schedule | None = None) -> Jump | None:
    """Read at most budget actual inputs. The first different digit is at j."""
    check(x, budget)
    plan = schedule(x) if plan is None else plan
    w = plan.shift(x)
    p, u = plan.pairs[-1]
    y, place = x, 3**ternary(x)
    for j in range(min(budget, p-w)):
        t = w+j+1
        expected = 2 + (t-1)*u//p - t*u//p
        digit = 1 + (y >= 2*place)
        odd = y % 2
        if digit == 1 and not odd:
            place //= 3
        elif digit == 2 and odd:
            place *= 3
        y = (3*y+1)//2 if odd else y//2
        if digit != expected:
            if (expected, digit) != (1, 2):
                raise AssertionError("wrong direction at first mismatch")
            count = t*u//p + ternary(y) - ternary(x) - w*u//p - 1
            return Jump(p, w, j, plan.pick(t), y, count)
    if budget >= p-w:
        raise AssertionError("the schedule must contain a mismatch")
    return None


class Trace(NamedTuple):
    jumps: tuple[Jump, ...]
    result: Clock | Cycle | None


def trace(x: int, budget: int) -> Trace:
    """The total budget includes the detecting jump even on powers of two.

    Only complete jumps are reported. A pending trace says nothing about
    escape. The length five takes precedence over a simultaneous carry.
    """
    check(x, budget)
    jumps = []
    start, elapsed, odd, weight, places = x, 0, 0, 0, 0
    while elapsed < budget:
        row = scan(x, budget-elapsed)
        if row is None:
            break
        jumps.append(row)
        if row.k == 5:
            if x & (x-1):
                raise AssertionError("length five requires a power of two")
            return Trace(tuple(jumps), Clock(elapsed+x.bit_length()-1, odd))
        elapsed += row.j+1
        odd += row.odd
        p, u = schedule(x).pairs[-1]
        weight += row.k
        places += row.k*u//p
        if compare(1, 2*weight, 1, 2*places+1) >= 0:
            return Trace(tuple(jumps), _cycle(start, elapsed))
        x = row.y
    return Trace(tuple(jumps), None)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("starts", type=int, nargs="+")
    parser.add_argument("--budget", type=int, default=1000, help="total actual shortcuts")
    parser.add_argument("--range", dest="n", type=int, help="one scan with a common bound")
    args = parser.parse_args()
    for x in args.starts:
        if args.n is not None:
            print(x, scan(x, args.budget, schedule(args.n)) or "pending")
            continue
        rows, result = trace(x, args.budget)
        lengths = [r.k for r in rows]
        exits = [r.y for r in rows]
        print(x, lengths, exits, result if result is not None else "pending")
        if isinstance(result, Clock):
            print("ordinary first visit", result.time)


if __name__ == "__main__":
    main()

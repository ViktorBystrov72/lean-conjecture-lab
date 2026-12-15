"""Exact inverse tests for dyadic drops, ternary triples and the diagonal.

The inverse search has exponential worst-case time. The stack needs at most
one pending sibling per shortcut. Full rows use exponential memory as well.
"""

from __future__ import annotations

from argparse import ArgumentParser
from fractions import Fraction
from typing import Iterator, NamedTuple

from verify_delay import check
from verify_dyadic import Table, density, rows
from verify_linear_scan import grow


class Path(NamedTuple):
    source: int
    time: int


def competitor(k: int, d: int, z: int, a: int, b: int) -> Path | None:
    """Find a path to z with d odd steps, time s <= k and source y < 2^s a/b."""
    if min(k, d, a) < 0 or min(b, z) < 1:
        raise ValueError("invalid inverse problem")
    stack = [(z, 0, d, 3**d)]
    while stack:
        y, s, r, power = stack.pop()
        if not r:
            if b*y < a << s:
                return Path(y, s)
            continue
        if s+r > k or not y % 3:
            continue
        # The remaining r odd steps contribute at most (3/2)^r - 1.
        if power*((a << (s+r))+b) <= (b*(y+1)) << r:
            continue
        stack.append((2*y, s+1, r, power))
        if y % 3 == 2:
            stack.append((2*(y//3)+1, s+1, r-1, power//3))
    return None


def read(x: int, d: int) -> tuple[int, int]:
    """Time and odd endpoint of the restored depth-d image."""
    check(x, d)
    for _ in range(d):
        x = grow(x)
    t = (x & -x).bit_length()-1
    return t, x >> t


def retained(x: int, d: int) -> bool:
    if x % 2 == 0:
        raise ValueError("odd source required")
    t, z = read(x, d)
    return t <= 4*d and competitor(4*d, d, z, x, 1 << t) is None


def first_drop(x: int, budget: int) -> int | None:
    """The first failure, or None if the entire tested prefix survives."""
    check(x, budget)
    if retained(x, budget):
        return None
    lo, hi = 0, budget
    while hi-lo > 1:
        mid = (lo+hi)//2
        if retained(x, mid):
            lo = mid
        else:
            hi = mid
    return hi


def passes_at(d: int, z: int, a: int, b: int) -> bool:
    """Compare V_d(z)/z with a/b, using zero for multiples of three."""
    if min(z, d, b) < 1 or not 0 <= a <= b:
        raise ValueError("positive depth and target, threshold in [0,1] required")
    return z % 3 == 0 or competitor(4*d, d, z, (b-a)*z, b*3**d) is None


def passes(z: int, a: int, b: int) -> bool:
    return passes_at(z, z, a, b)


def window_check(m: int, bound: int) -> bool:
    if min(m, bound) < 0:
        raise ValueError("negative range")
    if bound < m:
        return False
    for z in range(3, bound+1):
        if z % 18 in (2, 8) and not passes(z, 3, 7):
            return False
    for z in range(bound+1, (3*bound+1)//2+1):
        if z % 3 == 2 and not passes(z, 1, 32*m+1):
            return False
    return True


def budget_size(bound: int) -> int:
    """Least D with D >= B or D^20 >= 15^20 B^19."""
    if bound < 0:
        raise ValueError("negative bound")
    target = 15**20 * bound**19
    lo, hi = -1, bound
    while hi - lo > 1:
        mid = (hi+lo)//2
        if mid**20 >= target:
            hi = mid
        else:
            lo = mid
    return hi


def avoids(z: int, steps: int) -> bool:
    """Return True if no positive return time to z is at most steps."""
    check(z, steps)
    y = z
    for _ in range(steps):
        y = (3*y+1)//2 if y % 2 else y//2
        if y == z:
            return False
    return True


def barrier_check(m: int, bound: int, steps: int | None = None) -> bool:
    """Check possible cycle maxima and the entire outer window at depth D+1."""
    size = budget_size(bound)
    if steps is None:
        steps = size
    if min(m, steps) < 0:
        raise ValueError("negative range or budget")
    if bound < m or steps < size:
        return False
    for z in range(3, bound+1):
        if z % 18 in (2, 8) and not avoids(z, steps):
            return False
    return all(passes_at(steps+1, z, 1, 32*m+1)
               for z in range(bound+1, (3*bound+1)//2+1) if z % 3 == 2)


def correction(d: int, z: int, row: Table) -> Fraction:
    check(z, d)
    e = row[z % 3**d]
    return Fraction(e.numerator, 1 << e.time)


def increment(d: int, z: int, previous: Table, row: Table) -> Fraction:
    """Compare positive depths d and d-1 at the same odd target."""
    if d < 1 or z < 1 or not z % 2 or not z % 3:
        raise ValueError("need positive depth and odd target prime to three")
    e = row[z % 3**d]
    f = previous[z % 3**(d-1)]
    x = e.source(d, z)
    y = f.source(d-1, z)
    return Fraction(y << e.time, 1 << f.time)-3*x


class Change(NamedTuple):
    depth: int
    density: Fraction
    average: Fraction
    variation: Fraction
    negative: int
    zero: int
    fractional: int
    full: int


def changes(budget: int) -> Iterator[Change]:
    """Check every ternary triple and tabulate each full period."""
    source = rows(budget)
    previous = next(source)
    for d, row in enumerate(source, 1):
        modulus = 3**(d-1)
        scale = 1 << (4*d)
        total = variation = negative = zero = fractional = full = 0
        for v, f in previous.items():
            base = f.numerator * (scale >> f.time)
            old = modulus * (scale >> f.time)
            net = mass = 0
            for i in range(3):
                z = v+modulus*i
                if not z % 3:
                    continue
                e = row[z]
                score = e.numerator * (scale >> e.time)
                delta = score-base
                upper = modulus * (scale >> e.time)
                if d > 1:
                    y = f.source(d-1, z)
                    if not old * (-3, 4, 8)[y % 3] <= 16*delta <= 16*upper:
                        raise ArithmeticError("invalid increment bound")
                net += delta
                mass += upper
                total += score
                variation += abs(delta)
                if delta < 0:
                    negative += 1
                elif delta == 0:
                    zero += 1
                elif delta < upper:
                    fractional += 1
                elif delta == upper:
                    full += 1
                else:
                    raise ArithmeticError("increment exceeds one")
            if d > 1 and (16*net < 9*old or 4*mass <= 3*old):
                raise ArithmeticError("invalid triple bound")
        yield Change(d, density(row), Fraction(total, 3*modulus*scale),
                     Fraction(variation, 3*modulus*scale),
                     negative, zero, fractional, full)
        previous = row


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--drops", type=int, nargs="+", metavar="N",
                       help="odd sources to check up to --budget")
    modes.add_argument("--changes", type=int, metavar="D")
    modes.add_argument("--window", type=int, nargs=2, metavar=("M", "B"))
    modes.add_argument("--test", type=int, nargs=3, metavar=("Z", "A", "B"))
    modes.add_argument("--barrier", type=int, nargs=2, metavar=("M", "B"))
    modes.add_argument("--size", type=int, metavar="B")
    parser.add_argument("--budget", type=int, default=40)
    args = parser.parse_args()
    if args.drops:
        print("x first_drop")
        for x in args.drops:
            d = first_drop(x, args.budget)
            print(x, d if d is not None else "pending")
    elif args.changes is not None:
        print(*Change._fields)
        for row in changes(args.changes):
            print(*row)
    elif args.window:
        print(window_check(*args.window))
    elif args.barrier:
        print("steps", budget_size(args.barrier[1]), "passed", barrier_check(*args.barrier))
    elif args.size is not None:
        print(budget_size(args.size))
    else:
        print(passes(*args.test))


if __name__ == "__main__":
    main()

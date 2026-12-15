"""Exact finite comparisons and row counts for binary dilations.

The comparison uses a finite inverse tree, with no assumption on the
orbit. A certified visit to 1 allows an independent calculation using
the row expansion. Use small degrees for this second calculation.
"""

from __future__ import annotations

from argparse import ArgumentParser
from bisect import bisect_left
from typing import Iterator

from verify_census import size
from verify_delay import Clock, check, clock
from verify_linear_scan import grow


def preimages(target: int, depth: int, cutoff: int) -> Iterator[int]:
    """All positive w below cutoff with F^depth(w) = target.

    For F(w) = z one must have 3w = z - 2^r with r < v2(z).
    Conversely an integral quotient in that range has valuation r.
    Every step raises v2 by at least one and multiplies by at most four.
    """
    check(target, depth)
    if cutoff < 0:
        raise ValueError("negative cutoff")
    stack = [(target, depth)]
    while stack:
        z, d = stack.pop()
        if z >= cutoff << (2*d):
            continue
        if not d:
            yield z
            continue
        if z % 3 == 0:
            continue
        stop = (z & -z).bit_length() - 1
        # 2^r is 1 modulo 3 for even r and 2 for odd r.
        first = d - 1
        first += (z % 3 - 1 - first) % 2
        for r in range(first, stop, 2):
            stack.append(((z - (1 << r)) // 3, d-1))


def checked(n: int, bound: int, k: int) -> list[int]:
    check(n, k)
    z = n
    for _ in range(k):
        z = grow(z)
    return sorted(preimages(z << k, k, bound << k))


def compare(n: int, bound: int, k: int) -> tuple[int, int, bool]:
    """Counts below n and bound, followed by the finite inequality."""
    if bound < 0:
        raise ValueError("negative cutoff")
    points = checked(n, max(n, bound), k)
    left = bisect_left(points, n << k)
    total = bisect_left(points, bound << k)
    return left, total, total <= (k+1)*(left+1)


def degree(hit: Clock, bound: int) -> int:
    """Least nonnegative growth exponent, including the empty case."""
    if bound < 0:
        raise ValueError("negative cutoff")
    lhs, rhs = (3*bound) << (2*hit.d), 1 << (hit.t+2)
    d = 0
    while lhs > rhs:
        lhs *= 3
        rhs *= 4
        d += 1
    return d


def top(hit: Clock, bound: int) -> list[int]:
    """Recover the last possible row in one inverse step."""
    if bound == 0:
        return []
    d = degree(hit, bound)
    image = 1 << (2*(d+1)-hit.skew)
    return sorted(w for w in preimages(image, 1, bound*3**d) if not d or w % 3)


def budget(hit: Clock, bound: int) -> int:
    """A sufficient depth for exact synchronization at every scale."""
    if bound < 0:
        raise ValueError("negative cutoff")
    depth = hit.d
    lhs = 10**(depth+1)*(bound << (2*hit.d))
    rhs = 12**(depth+1) << hit.t
    while lhs > rhs:
        depth += 1
        lhs *= 10
        rhs *= 12
    return depth


def rows(hit: Clock, bound: int) -> list[list[int]]:
    """Full finite support. The tree can grow exponentially in the budget."""
    depth = budget(hit, bound)
    out = []
    for j in range(degree(hit, bound)+1):
        image = 1 << (2*(j+depth)-hit.skew)
        sources = preimages(image, depth, bound*3**j)
        out.append(sorted(w for w in sources if not j or w % 3))
    return out


def pool(data: list[list[int]], k: int) -> int:
    """Use the exact census, with Newton interpolation for large k."""
    if k < 0:
        raise ValueError("negative time")
    return sum(size(k, j, w) for j, row in enumerate(data) for w in row)


def main() -> None:
    p = ArgumentParser(description=__doc__)
    p.add_argument("starts", nargs="+", type=int)
    p.add_argument("--bound", type=int, help="strict cutoff, default n+1")
    p.add_argument("--clock", type=int, default=1000, help="odd steps to inspect")
    modes = p.add_mutually_exclusive_group()
    modes.add_argument("--compare", type=int, metavar="K", help="use only the finite test")
    modes.add_argument("--pool", type=int, metavar="K", help="expand rows for small degrees")
    args = p.parse_args()
    for n in args.starts:
        bound = n+1 if args.bound is None else args.bound
        if args.compare is not None:
            print(n, bound, args.compare, *compare(n, bound, args.compare))
            continue
        hit = clock(n, args.clock)
        if not isinstance(hit, Clock):
            print(n, hit)
            continue
        if args.pool is not None:
            data = rows(hit, bound)
            print(n, bound, data, "pool", pool(data, args.pool))
        else:
            print(n, bound, hit, "degree", degree(hit, bound), "top", len(top(hit, bound)),
                  "budget", budget(hit, bound))


if __name__ == "__main__":
    main()

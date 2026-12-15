"""Exact small examples for bounded inverse paths and aligned windows.

The route table stores one witness per time and ternary state. The window
test is a separate finite search. Use small parameters for both.
"""

from __future__ import annotations

from argparse import ArgumentParser
from itertools import combinations
from typing import NamedTuple

from verify_sync import Label
from verify_tilt import branch


class Route(NamedTuple):
    start: int
    exponents: tuple[int, ...]  # read from the target towards the start


class Block(NamedTuple):
    start: int
    time: int
    odd: int
    route: Route


def offsets(b: int, d: int, t: int) -> set[int]:
    """Offset classes for paths starting odd with last gap at least three."""
    if b < 0 or d < 1 or t < 0:
        raise ValueError("need nonnegative precision and time and positive odd count")
    if not 2*d+1 <= t <= 108*d:
        return set()
    modulus = 3**(b+d)
    result = set()
    for rest in combinations(range(1, t-d-1), d-1):
        pos = [j+p for j, p in enumerate((0,)+rest)]
        if any(q-p > 108 for p, q in zip(pos, pos[1:]+[t])):
            continue
        u = 0
        for p in pos:
            u = (3*u+(1 << p)) % modulus
        result.add(u)
    return result


def routes(z: int, b: int, d: int, t: int, cap: int = 108) -> dict[int, Route]:
    """One strictly increasing path from z for each reachable class mod 3**b."""
    if z <= 0 or z % 3 == 0 or min(b, d, t) < 0 or not 2 <= cap <= 108:
        raise ValueError("need a positive target prime to 3, nonnegative indices and 2 <= cap <= 108")
    if not 2*d <= t <= cap*d:
        return {}
    layer = {(0, z % 3**(b+d)): Route(z, ())}
    for left in reversed(range(d)):
        # Dividing by three consumes exactly one trit. The only equality
        # edge is 1 -> 1, which is rejected at the root before any merge.
        modulus = 3**(b+left)
        nxt = {}
        for (s, _), (v, word) in layer.items():
            lo = max(2, t-s-cap*left)
            hi = min(cap, t-s-2*left)
            for e in range(lo, hi+1):
                u, r = divmod((v << e)-1, 3)
                if r or u <= v or (left and u % 3 == 0):
                    continue
                nxt.setdefault((s+e, u % modulus), Route(u, word+(e,)))
        layer = nxt
    return {r: path for (_, r), path in layer.items()}


def first(y: int, z: int, t: int, d: int) -> bool:
    """Check first arrival from above with ordinary steps."""
    if z <= 0 or min(d, t) < 0:
        return False
    odd = 0
    for _ in range(t+d):
        if y <= z:
            return False
        odd += y % 2
        y = 3*y+1 if y % 2 else y//2
    return y == z and odd == d


def lift(x: int, width: int, s: int, z: int, d: int, t: int) -> Block:
    """Join a synchronized seed to a bounded inverse path."""
    if s < 0 or not 0 <= x < 1 << s or width < 1:
        raise ValueError("invalid seed, time or width")
    label = branch(s, 0, Label(0, x))
    if any(branch(s, 0, Label(0, x+i)) != label for i in range(1, width)):
        raise ValueError("the block has not synchronized")
    k, v = label
    route = routes(z, k, d, t).get(v)
    if route is None:
        raise ValueError("the residue is missing at these clocks")
    m, rem = divmod(route.start-v, 3**k)
    if rem or m < z:
        raise ValueError("insufficient room above the target")
    y = x+(m << s)
    if not all(first(y+i, z, s+t, k+d) for i in range(width)):
        raise ArithmeticError("first arrival failed")
    return Block(y, s+t, k+d, route)


def window(d: int, t: int, z: int) -> tuple[int, int]:
    """Inclusive bounds on positive integers in the real window."""
    if min(d, t) < 0 or z <= 0:
        raise ValueError("invalid clocks or target")
    p = 419*d//210-d//500000
    return max(1, ((z << t)-(1 << p))//3**d+1), (z << t)//3**d


def stays(y: int, z: int, deadline: int) -> bool:
    for _ in range(deadline):
        if y < z:
            return False
        y = 3*y+1 if y % 2 else y//2
    return y >= z


def remaining(n: int, d: int, t: int, deadline: int, z: int, r: int) -> list[int]:
    """Aligned blocks wholly in the window and above or at z through deadline."""
    if min(n, deadline) < 0 or not 0 <= r < 1 << n:
        raise ValueError("invalid precision, deadline or residue")
    lo, hi = window(d, t, z)
    size = 1 << n
    return [x for x in range(lo+(r-lo) % size, hi-size+2, size)
            if all(stays(x+i, z, deadline) for i in range(size))]


def passes(n: int, deadline: int) -> bool:
    """The finite predicate Route.test. Do not extrapolate from one success."""
    if min(n, deadline) < 0:
        raise ValueError("negative precision or deadline")
    d = n*n
    return all(any(len(remaining(n, d, 2*d, deadline, z, r)) < 1 << (d//165)
                   for r in range(1 << n))
               for z in range(2, n+1) if z % 3)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--offsets", type=int, nargs=3, metavar=("TRITS", "ODD", "TIME"))
    mode.add_argument("--table", type=int, nargs=4, metavar=("Z", "TRITS", "ODD", "TIME"))
    mode.add_argument("--lift", type=int, nargs=6,
                      metavar=("START", "WIDTH", "SEED_TIME", "Z", "ODD", "TIME"))
    mode.add_argument("--test", type=int, nargs=2, metavar=("N", "DEADLINE"))
    args = parser.parse_args()
    try:
        if args.offsets:
            b, d, t = args.offsets
            print("offsets", len(offsets(b, d, t)), "of", 2*3**(b+d-1))
        elif args.table:
            z, b, d, t = args.table
            tab = routes(z, b, d, t)
            print("covered", len(tab), "of", 3**b)
            if tab:
                r = min(tab)
                print("residue", r, tab[r])
        elif args.lift:
            print(lift(*args.lift))
        else:
            print(passes(*args.test))
    except ValueError as problem:
        parser.error(str(problem))


if __name__ == "__main__":
    main()

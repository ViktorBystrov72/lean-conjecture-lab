"""Exact counts of consecutive starts with the same shortcut labels.

The cost grows rapidly with the odd count d. At fixed d the only dependence
on an arbitrarily large time is the evaluation of a binomial polynomial.
"""

from __future__ import annotations

from argparse import ArgumentParser
from collections import Counter, defaultdict
from math import comb, prod
from typing import Iterator, NamedTuple

from verify_census import span


class Prefix(NamedTuple):
    t: int
    a: int
    p: int
    z: int


class Schedule(NamedTuple):
    time: int
    period: int
    offset: int


def horizon(d: int) -> int:
    if d < 0:
        raise ValueError("negative odd count")
    return (4**d * prod(1 + 3**i for i in range(d))).bit_length()


def _child(states, bit, d):
    child = []
    for z, p in states:
        x = z + bit * 3**p
        if x % 2:
            if p == d:
                return None
            child.append(((3*x + 1)//2, p + 1))
        else:
            child.append((x//2, p))
    return child


def first_mergers(width: int, d: int, stop: int | None = None) -> Iterator[Prefix]:
    """Disjoint dyadic classes, stopped at the first equality of both labels."""
    if width < 1 or (stop is not None and stop < 0):
        raise ValueError("invalid width or time")
    h = horizon(d)
    limit = h if stop is None else min(h, stop)
    stack = [(0, 0, [(i, 0) for i in range(width)])]
    while stack:
        t, a, states = stack.pop()
        if all(s == states[0] for s in states):
            z, p = states[0]
            yield Prefix(t, a, p, z)
            continue
        if t == h:
            raise ArithmeticError("unmerged prefix at the proven horizon")
        if t == limit:
            continue
        for bit in (1, 0):
            child = _child(states, bit, d)
            if child is not None:
                stack.append((t + 1, a + (bit << t), child))


def minimum(width: int) -> tuple[int, list[Prefix]]:
    """The least common odd count and every first merger at that weight."""
    d = 0
    while True:
        leaves = list(first_mergers(width, d))
        if leaves:
            return d, leaves
        d += 1


def schedule(prefix: Prefix) -> Schedule:
    """At a minimum-weight leaf, D = time + period*j and 3^p*x + offset = 2^(D-p)."""
    t, a, p, z = prefix
    if not p:
        raise ValueError("a schedule requires positive weight")
    m = 3**p
    period = span(0, p)
    value = 4 % m
    for j in range(period):
        if value == z:
            return Schedule(t + j + 2 + p, period, (z << t) - m*a)
        value = 2*value % m
    raise ArithmeticError("the target did not visit the expected unit")


def _backward(rows, moduli):
    """Row j counts starts in cells modulo 3^(d-j) with j odd inputs."""
    out = [defaultdict(int) for _ in rows]
    for j, row in enumerate(rows):
        for z, n in row.items():
            out[j][2*z % moduli[j]] += n
            if j + 1 < len(rows) and z % 3 == 2:
                out[j+1][((2*z - 1)//3) % moduli[j+1]] += n
    return out


def _increment(k: int, h: int, q: int, cells: list[int]) -> int:
    """Sum the cell increments along q turns, using the Newton table."""
    d = len(cells)
    row = [comb(k, b) for b in range(d)]
    total = 0
    for i in range(min(d, q)):
        total += comb(q, i+1) * sum(x*y for x, y in zip(cells, row))
        row = [sum(row[j]*comb(h, b-j) for j in range(i, b)) for b in range(d)]
    return total


def count(width: int, k: int, d: int, y: int = 4) -> int:
    """Count x with (T^k(x+i),u_k(x+i)) = (y,d) for 0 <= i < width."""
    if min(k, d, y) < 0 or width < 1:
        raise ValueError("invalid time, odd count, target or width")
    if k < d or (d and y % 3 == 0):
        return 0
    leaves = list(first_mergers(width, d, k))
    if not leaves:
        return 0
    h = span(0, d)
    origin = max(s.t for s in leaves)
    q, r = divmod(k - origin, h)
    base = origin + r

    # Each leaf has its own suffix length. Use the same q for every leaf.
    requests = defaultdict(list)
    for t, _, p, z in leaves:
        requests[base - t].append((d - p, z))
    moduli = [3**(d - j) for j in range(d + 1)]
    rows = [{y % moduli[0]: 1}] + [{} for _ in range(d)]
    total = 0
    for time in range(max(max(requests), h if q else 0) + 1):
        if time:
            rows = _backward(rows, moduli)
        total += sum(rows[j].get(z, 0) for j, z in requests.get(time, ()))
        if q and time == h:
            groups = Counter((s.t, s.p) for s in leaves if s.p < d)
            for (t, p), n in groups.items():
                cells = [rows[d-p-b].get(0, 0) for b in range(d-p)]
                total += n * _increment(base-t, h, q, cells)
    return total


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int, help="number of consecutive starts")
    parser.add_argument("k", type=int, nargs="?", help="shortcut steps to target")
    parser.add_argument("d", type=int, nargs="?", help="odd inputs")
    parser.add_argument("--target", type=int, default=4)
    args = parser.parse_args()
    if args.k is None:
        if args.width < 2 or args.target != 4:
            parser.error("minimum schedules require width >= 2 and target 4")
        p, leaves = minimum(args.width)
        print(f"minimum = {p}, multiplicity = {len(leaves)}")
        for s in leaves:
            print(s, schedule(s))
    else:
        if args.d is None:
            parser.error("supply both k and d")
        print(f"windows = {count(args.width, args.k, args.d, args.target)}")
        if args.target == 4:
            print(f"first visit after {args.k+args.d+2} ordinary steps")


if __name__ == "__main__":
    main()

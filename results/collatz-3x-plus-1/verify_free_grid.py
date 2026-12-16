"""Optimal free-center partitions on a fixed Collatz grid.

All comparisons are exact. A failed block can change the center without
cutting the interval. An actual cut records the two incompatible dates.
See quarter-grid.md. The full mode simulates independent layers serially.
"""

from __future__ import annotations

from argparse import ArgumentParser
from fractions import Fraction
from typing import Iterator, NamedTuple

from verify_delay import Clock, check
from verify_quarter_grid import State, advance


class Plan(NamedTuple):
    clock: Clock | None
    shifts: tuple[int, ...]         # center changes within a feasible part
    cuts: tuple[tuple[int, int], ...]  # disjoint obstructions (i,j]
    blocks: int
    path: int


class Link(NamedTuple):
    end: State | Clock
    cap: tuple[Fraction, int]  # least upper endpoint among the sources


def endpoint(node: State, offset: int) -> Fraction:
    return Fraction((4*node.y+1+offset) << node.i, 3**node.a)


def rows(root: State, distance: int, center: Fraction, radius: int) -> Iterator[State]:
    """Independently list all possible targets after distance shortcuts."""
    if distance < 0 or radius < 0:
        raise ValueError("negative distance or radius")
    if not distance:
        yield root
        return
    i = root.i+distance
    denominator = center.denominator << i
    v = center.numerator*3**root.a
    high = (radius-1)*denominator
    low = (min(radius, 3)+1)*denominator
    divisor = 4*denominator
    for a in range(root.a, root.a+distance+1):
        lo = max(1, -((low-v)//divisor))
        hi = (v+high)//divisor
        for y in range(lo, hi+1):
            if not a or y % 3:
                yield State(i, a, y)
        v *= 3


def _join(first: Link, row: dict[State, Link]) -> Link:
    # A miss stays a miss, even when the following rows happen to be listed.
    if isinstance(first.end, Clock) or first.end not in row:
        return first
    second = row[first.end]
    return Link(second.end, min(first.cap, second.cap))


def _batch(root: State, limit: int, jump: int, center: Fraction,
           radius: int) -> tuple[Link, int]:
    # A batch contains at most one row in lazy mode. In full mode every
    # local map uses only the confirmed starting triple and the center.
    layers = []
    count = 0
    for i in range(root.i, limit, jump):
        span = min(jump, limit-i)
        layer = {s: Link(advance(s, span), (endpoint(s, radius), s.i))
                 for s in rows(root, i-root.i, center, radius)}
        layers.append(layer)
        count += len(layer)
    while len(layers) > 1:
        merged = []
        for left, right in zip(layers[::2], layers[1::2]):
            merged.append({s: _join(link, right) for s, link in left.items()})
        if len(layers) % 2:
            merged.append(layers[-1])
        layers = merged
    return layers[0][root], count


def solve(x: int, horizon: int, jump: int, radius: int, *, lazy: bool = False) -> Plan:
    """Grid dates are 0, jump, ... strictly before the first hit or horizon."""
    check(x, horizon)
    if jump < 1 or radius < 0:
        raise ValueError("expected positive jump and nonnegative radius")
    if x == 1 or not horizon:
        return Plan(Clock(0, 0) if x == 1 else None, (), (), 0, 0)

    current = State(0, 0, x)
    shift = min(radius, 3)
    center = endpoint(current, shift)
    cap = endpoint(current, radius), 0
    changes = []
    certificates = []
    blocks = path = 0
    batch_size = 1
    while True:
        limit = min(horizon, current.i+batch_size*jump)
        link, count = _batch(current, limit, jump, center, radius)
        blocks += count
        end = link.end
        stop = end.t if isinstance(end, Clock) else end.i
        path += (stop-current.i+jump-1)//jump
        if isinstance(end, Clock) or stop == horizon:
            return Plan(end if isinstance(end, Clock) else None, tuple(changes),
                        tuple(certificates), blocks, path)
        cap = min(cap, link.cap)
        current = end
        floor = endpoint(current, -radius)
        if center >= floor:
            if stop != limit:
                raise ArithmeticError("an admissible intermediate state was omitted")
            if not lazy:
                batch_size *= 2
            continue
        # All upper endpoints ahead of this date dominate its safe center.
        # No previously satisfied lower endpoint can be lost by increasing it.
        safe = endpoint(current, shift)
        if cap[0] < floor:
            certificates.append((cap[1], current.i))
            cap = endpoint(current, radius), current.i
            center = safe
        else:
            changes.append(current.i)
            center = min(safe, cap[0])
        batch_size = 1


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("--horizon", type=int, required=True, help="shortcut limit")
    parser.add_argument("--jump", type=int, required=True, help="grid spacing")
    parser.add_argument("--radius", type=int, required=True, help="units of 4y+1")
    parser.add_argument("--lazy", action="store_true", help="compute only reached blocks")
    args = parser.parse_args()
    if min(args.x-1, args.horizon, args.jump-1, args.radius) < 0:
        parser.error("expected positive x and jump, nonnegative horizon and radius")
    plan = solve(args.x, args.horizon, args.jump, args.radius, lazy=args.lazy)
    c = plan.clock
    if c is None:
        print(f"no first visit through shortcut {args.horizon}")
    else:
        print(f"first visit: shortcuts={c.t}, odd={c.d}, ordinary={c.time}")
    print(f"center adjustments={list(plan.shifts)}, disjoint conflicts={list(plan.cuts)}")
    print(f"block evaluations={plan.blocks}, path blocks={plan.path}")


if __name__ == "__main__":
    main()

"""Finite first visits by grids with a moving affine center.

No count, trajectory or intermediate value is required. Each grid constructs
all its local maps independently, then joins them by a balanced tree. A miss
supplies an exact new starting state. Use --lazy to evaluate only the path.
The script executes the parallel jobs serially. See quarter-grid.md.
"""

from __future__ import annotations

from argparse import ArgumentParser
from typing import Iterator, NamedTuple

from verify_delay import Clock, check
from verify_marked_jump import block, first_in_block


class State(NamedTuple):
    i: int
    a: int
    y: int


class Result(NamedTuple):
    clock: Clock | None
    initial: int
    centers: tuple[int, ...]
    blocks: int  # independent block evaluations, including calibration
    path: int    # number of blocks on the actual path


def initial_run(x: int, horizon: int) -> State:
    """Skip all available initial odd inputs above 1 by a single identity."""
    check(x, horizon)
    if x == 1:
        return State(0, 0, 1)
    w = x+1
    r = min(horizon, (w & -w).bit_length()-1)
    return State(r, r, (w >> r)*3**r-1)


def _bounds(v: int, k: int, radius: int) -> range:
    # 0 <= (4*y+1)*2**k - v <= radius*2**k
    unit = 1 << k
    lo = max(1, -((unit-v) >> (k+2)))
    hi = (v+(radius-1)*unit) >> (k+2)
    return range(lo, hi+1)


def listed(root: State, node: State, radius: int) -> bool:
    """Test the integer inequalities using only the anchor and a proposed row."""
    k, d = node.i-root.i, node.a-root.a
    if k == 0:
        return node == root
    if not 0 <= d <= k or (node.a and node.y % 3 == 0):
        return False
    return node.y in _bounds((4*root.y+1)*3**d, k, radius)


def rows(root: State, k: int, radius: int) -> Iterator[State]:
    """Generate just one grid layer at distance k from the anchor."""
    if k < 0 or radius < 0:
        raise ValueError("negative distance or radius")
    if k == 0:
        yield root
        return
    v = 4*root.y+1
    for d in range(k+1):
        a = root.a+d
        for y in _bounds(v, k, radius):
            if not a or y % 3:
                yield State(root.i+k, a, y)
        v *= 3


def advance(s: State, span: int) -> Clock | State:
    """A hit has priority, even if a block overshoots it by many steps."""
    if s.y == 1:
        return Clock(s.i, s.a)
    part = block(s.y, span)
    first = first_in_block(s.y, span, part)
    if first is not None:
        return Clock(s.i+first.t, s.a+first.d)
    return State(s.i+span, s.a+part.odd, part.value)


def phase(root: State, horizon: int, jump: int, radius: int, *,
          lazy: bool = False) -> tuple[Clock | State, int]:
    """End at the first hit, the first unlisted boundary, or the horizon."""
    if root.i >= horizon or jump < 1 or radius < 0:
        raise ValueError("positive remaining horizon and jump, nonnegative radius required")
    if lazy:
        current = root
        count = 0
        while True:
            end = advance(current, min(jump, horizon-current.i))
            count += 1
            if (isinstance(end, Clock) or end.i == horizon
                    or not listed(root, end, radius)):
                return end, count
            current = end

    # No layer requires the output of another. The dictionaries represent
    # partial maps with every unlisted target retained as an exact stop.
    layers = []
    count = 0
    for i in range(root.i, horizon, jump):
        span = min(jump, horizon-i)
        row = {s: advance(s, span) for s in rows(root, i-root.i, radius)}
        layers.append(row)
        count += len(row)
    while len(layers) > 1:
        merged = []
        for left, right in zip(layers[::2], layers[1::2]):
            merged.append({s: right.get(z, z) for s, z in left.items()})
        if len(layers) % 2:
            merged.append(layers[-1])
        layers = merged
    return layers[0][root], count


def solve(x: int, horizon: int, jump: int, radius: int, *,
          lazy: bool = False, calibrate: bool = True) -> Result:
    """Exact decision through horizon shortcuts, with restarts if necessary."""
    check(x, horizon)
    if jump < 1 or radius < 0:
        raise ValueError("positive jump and nonnegative radius required")
    start = initial_run(x, horizon)
    if x == 1:
        return Result(Clock(0, 0), 0, (), 0, 0)
    centers = []
    root = start
    blocks = path = 0
    while root.i < horizon:
        if calibrate and not path:
            end, count = advance(root, min(jump, horizon-root.i)), 1
        else:
            centers.append(root.i)
            end, count = phase(root, horizon, jump, radius, lazy=lazy)
        blocks += count
        stop = end.t if isinstance(end, Clock) else end.i
        path += (stop-root.i+jump-1)//jump
        if isinstance(end, Clock):
            return Result(end, start.i, tuple(centers), blocks, path)
        if end.i <= root.i:
            raise ArithmeticError("failure to advance")
        root = end
    return Result(None, start.i, tuple(centers), blocks, path)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("--horizon", type=int, required=True, help="shortcut limit")
    parser.add_argument("--jump", type=int, required=True, help="grid spacing")
    parser.add_argument("--radius", type=int, default=16, help="radius in units of 4y+1")
    parser.add_argument("--lazy", action="store_true", help="only evaluate visited rows")
    parser.add_argument("--no-calibration", action="store_true",
                        help="start the first grid right after the initial odd run")
    args = parser.parse_args()
    if args.x < 1 or args.horizon < 0 or args.jump < 1 or args.radius < 0:
        parser.error("require positive x and jump, nonnegative horizon and radius")
    result = solve(args.x, args.horizon, args.jump, args.radius, lazy=args.lazy,
                   calibrate=not args.no_calibration)
    c = result.clock
    if c is None:
        print(f"no first visit through shortcut {args.horizon}")
    else:
        print(f"first visit: shortcuts={c.t}, odd={c.d}, ordinary={c.time}")
    print(f"initial odds={result.initial}, grid anchors={list(result.centers)}")
    print(f"block evaluations={result.blocks}, path blocks={result.path}")


if __name__ == "__main__":
    main()

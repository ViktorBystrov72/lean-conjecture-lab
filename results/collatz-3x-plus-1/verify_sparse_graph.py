"""First arrivals by independent short blocks and a sparse list of states.

The full mode constructs all links and composes them by pointer doubling.
The on-demand mode visits only the needed links. Both are sound on all
positive inputs. A missing link proves nothing about eventual arrival.
See sparse-graph.md, in particular (4c).
"""

from __future__ import annotations

from argparse import ArgumentParser
from functools import cache
from math import isqrt
from typing import Iterator, NamedTuple

from verify_clock_formula import lift
from verify_delay import Clock, check
from verify_marked_jump import Block, block, first_in_block


class State(NamedTuple):
    i: int
    a: int
    y: int


class Result(NamedTuple):
    clock: Clock | None
    states: int  # Number of states at which a local link was evaluated.
    links: int   # Number on the path from the root, including the last test.


def _parameters(horizon: int, width: int, jump: int) -> int:
    if horizon < 0 or width < 0 or jump < 160:
        raise ValueError("nonnegative horizon and width, jump >= 160 required")
    return jump // 4


@cache
def eighth(e: int) -> int:
    """The forty possible integer corrections in (4c)."""
    if not 25 <= e <= 64:
        raise ValueError("exponent index outside [25,64]")
    return isqrt(isqrt(isqrt(1 << e)))


def _value(x: int, i: int, a: int, e: int) -> int:
    p = (16 * x * 3**a) >> i
    return (p + eighth(e) - 1) // 16


def candidate(x: int, i: int, a: int, width: int, jump: int) -> int | None:
    """Only the start, proposed clocks and list parameters enter the formula."""
    check(x, i)
    period = _parameters(i, width, jump)
    if not 0 <= a <= i or abs(2*a - i) > width:
        return None
    e = 25 + (7 - 7*i + 12*a) % period
    if e > 64:
        return None
    return _value(x, i, a, e) or None


def states(x: int, horizon: int, width: int, jump: int) -> Iterator[State]:
    """Generate strips directly, even when the jump exceeds the band width."""
    check(x, horizon)
    period = _parameters(horizon, width, jump)
    w = min(width, horizon)
    for h in range(-w, w+1):
        # h = 2*a-i, so 7*i-12*a = i-6*h. The endpoints are inclusive.
        start = -((6*h + 7 - abs(h)) // period)
        stop = (horizon - 6*h + 32) // period
        for m in range(start, stop+1):
            center = m*period + 6*h
            lo = max(abs(h), center-32)
            hi = min(horizon, center+7)
            for i in range(lo + (h-lo) % 2, hi+1, 2):
                a = (i+h)//2
                y = _value(x, i, a, 32 + center - i)
                if y:
                    yield State(i, a, y)


@cache
def _signature(low: int) -> int:
    """Necessary eight-bit parity test, never used as proof of equality."""
    return block(low or 256, 8, record=True).bits


def _segment(node: State, horizon: int, jump: int, *,
             record: bool) -> tuple[int, Block, Clock | None] | Clock | None:
    i, a, y = node
    if y == 1:
        return Clock(i, a)
    span = min(jump, horizon-i)
    if span <= 0:
        return None
    if y == 2:
        return Clock(i+1, a)
    summary = block(y, span, record=record)
    local = first_in_block(y, span, summary)
    hit = Clock(i+local.t, a+local.d) if local is not None else None
    return span, summary, hit


def link(x: int, node: State, horizon: int, width: int,
         jump: int) -> State | Clock | None:
    """Take the earliest represented state or terminal hit in a local block."""
    part = _segment(node, horizon, jump, record=True)
    if part is None or isinstance(part, Clock):
        return part
    i, a, y = node
    span, summary, hit = part

    # Only the transcript is inspected here. Each equality test is
    # an independent affine lift from y, with no intermediate state.
    bits = summary.bits
    stop = hit.t-i if hit is not None else span+1
    for j in range(1, stop):
        u = a + (bits & ((1 << j)-1)).bit_count()
        z = candidate(x, i+j, u, width, jump)
        if z is None:
            continue
        if j+8 <= span and _signature(z % 256) != (bits >> j) & 255:
            continue
        if lift(y, j)[0] == z:
            return State(i+j, u, z)
    return hit


def level(x: int, node: State) -> int:
    """Floor of (4), using a positive integer and no real logarithms."""
    i, a, y = node
    scaled = ((y+1) << i) - x*3**a
    if scaled <= 0:
        raise ValueError("the logarithmic correction must be positive")
    return (scaled**8).bit_length()-1-i-12*a


def crossing_link(x: int, node: State, horizon: int, width: int,
                  jump: int) -> State | Clock | None:
    """Take an upward crossing or a marked hit. No local parity string is needed."""
    part = _segment(node, horizon, jump, record=False)
    if part is None or isinstance(part, Clock):
        return part
    span, summary, hit = part
    if hit is not None:
        return hit
    if node.i+span == horizon:
        return None
    period = _parameters(horizon, width, jump)
    low = node
    high = State(node.i+span, node.a+summary.odd, summary.value)
    threshold = level(x, high)//period*period
    if level(x, low) >= threshold:
        return None
    # Only the two opposite inequalities at the ends are invariant.
    # The level function itself need not be monotone.
    while high.i-low.i > 1:
        size = (high.i-low.i)//2
        half = block(low.y, size)
        mid = State(low.i+size, low.a+half.odd, half.value)
        if level(x, mid) < threshold:
            low = mid
        else:
            high = mid
    if high.y == candidate(x, high.i, high.a, width, jump):
        return high
    return None


def solve(x: int, horizon: int, width: int, jump: int, *,
          lazy: bool = False, crossing: bool = False) -> Result:
    """Certify a first visit through 'horizon' shortcuts, or return no answer."""
    check(x, horizon)
    _parameters(horizon, width, jump)
    root = State(0, 0, x)
    edge = crossing_link if crossing else link
    if lazy:
        current = root
        steps = 0
        while True:
            target = edge(x, current, horizon, width, jump)
            steps += 1
            if not isinstance(target, State):
                return Result(target, steps, steps)
            current = target

    # The dictionary comprehension evaluates independent jobs serially.
    # Only the joins use results from other rows. Each nonterminal edge
    # strictly increases time, so at most len(table) tests are needed.
    table = {s: (edge(x, s, horizon, width, jump), 1)
             for s in states(x, horizon, width, jump)}
    for _ in range(len(table).bit_length()):
        if not isinstance(table[root][0], State):
            break
        merged = {}
        for s, (target, length) in table.items():
            if isinstance(target, State):
                nxt, more = table[target]
                merged[s] = (nxt, length+more)
            else:
                merged[s] = (target, length)
        table = merged
    answer, steps = table[root]
    if isinstance(answer, State):
        raise ArithmeticError("non-increasing link in the graph")
    return Result(answer, len(table), steps)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("--horizon", type=int, required=True, help="shortcut budget")
    parser.add_argument("--width", type=int, required=True, help="bound on |2*a-i|")
    parser.add_argument("--jump", type=int, default=256, help="maximal local jump (>=160)")
    parser.add_argument("--lazy", action="store_true", help="evaluate only reached rows")
    parser.add_argument("--crossing", action="store_true",
                        help="bisect a level crossing without recording the parity word")
    args = parser.parse_args()
    if args.x < 1 or min(args.horizon, args.width) < 0 or args.jump < 160:
        parser.error("require x>0, nonnegative horizon and width, and jump>=160")
    result = solve(args.x, args.horizon, args.width, args.jump,
                   lazy=args.lazy, crossing=args.crossing)
    if result.clock is None:
        print("no certificate with these graph parameters")
    else:
        c = result.clock
        print(f"first visit: shortcuts={c.t}, odd={c.d}, ordinary={c.time}")
    print(f"evaluated states={result.states}, path tests={result.links}")


if __name__ == "__main__":
    main()

"""Read first-visit clocks from shortcut endpoints with a finite budget."""

from __future__ import annotations

from argparse import ArgumentParser
from typing import Iterator, NamedTuple

from verify_delay import Clock, check
from verify_joint import ternary
from verify_residue import prefix, slot


class Request(NamedTuple):
    index: int
    time: int
    endpoint: int


class Block(NamedTuple):
    width: int
    endpoint: int
    odd: int


def marker(x: int, j: int) -> int:
    """4 means exact, at most 2 means past the first visit, else inconclusive."""
    return prefix(4 * x, slot(x, j))[0]


def requests(x: int, budget: int) -> Iterator[Request]:
    """Try counts starting at zero, spending at most budget shortcuts in total."""
    check(x, budget)
    y, elapsed, j = x, 0, 0
    while True:
        t = slot(x, j)
        if t > budget:
            return
        y = prefix(y, t - elapsed)[0]
        yield Request(j, t, y)
        if y == 1:
            return
        j += ternary(3 * y // 2)
        elapsed = t


def block(x: int) -> Block:
    """Use only the endpoint of a block, ignoring the prefix's odd counter."""
    check(x, 0)
    width = (x - 1).bit_length()
    y = prefix(x, width)[0]
    return Block(width, y, ternary(2 * y))


def blocks(x: int, limit: int) -> Iterator[Block]:
    """Stop at the first visit or after limit blocks, whichever comes first."""
    check(x, limit)
    for _ in range(limit):
        if x == 1:
            return
        b = block(x)
        yield b
        x = b.endpoint


def allowance(x: int, budget: int) -> int | None:
    """Largest d such that x * 6**d <= 2**budget, if there is one."""
    check(x, budget)
    if (x - 1).bit_length() > budget:
        return None
    q = (1 << budget) // x
    lo, hi = 0, q.bit_length()
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if 6**mid <= q:
            lo = mid
        else:
            hi = mid
    return lo


def checks(limit: int) -> int:
    b = ternary(limit + 1)
    return (2 * limit + 3**b - 1) // (2 * (b + 1)) + 1


def by_time(x: int, budget: int) -> Clock | None:
    """Return the first clock if reached within budget ordinary steps.

    None only excludes visits through the requested time.
    """
    limit = allowance(x, budget)
    if limit is None:
        return None
    t, d = 0, 0
    for width, x, odd in blocks(x, checks(limit)):
        t += width
        d += odd
        if d > limit:
            return None
    return Clock(t, d) if x == 1 else None


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("budget", type=int, help="ordinary step budget")
    args = parser.parse_args()
    x, budget = args.x, args.budget
    limit = allowance(x, budget)
    if limit is None:
        print("No visit through the deadline. The initial width exceeds it.")
        return
    print(f"odd allowance {limit}, block limit {checks(limit)}")
    t, d = 0, 0
    for n, b in enumerate(blocks(x, checks(limit)), 1):
        t, d = t + b.width, d + b.odd
        print(f"{n:3}  t={t}  d={d}  y={b.endpoint}")
        if d > limit:
            break
    clock = by_time(x, budget)
    if clock is None:
        print(f"No visit through step {budget}.")
        return
    print(f"First ordinary time {clock.time}, marker {marker(x, clock.d)}.")
    print("Requested counts", [r.index for r in requests(x, clock.t)])


if __name__ == "__main__":
    main()

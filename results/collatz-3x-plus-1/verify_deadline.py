"""Compute the least meeting deadline by a recurrence on signed differences.

The number of states grows rapidly with d. At each node the two possible
left parities are realized by the next free bit of the common lift.
"""

from __future__ import annotations

from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from verify_coalescence import horizon
from verify_gap import Pair, labels


class Deadline(NamedTuple):
    d: int
    threshold: int
    upper: int
    states: int
    witness: int


def threshold(d: int) -> Deadline:
    """Find the longest nonmeeting prefix with both counts at most d."""
    if d < 0:
        raise ValueError("negative odd budget")
    powers = [3**i for i in range(d+1)]

    def next_states(a, b, delta):
        # a,b are the remaining odd budgets and delta = 3^a z - 3^b w.
        for p in (0, 1):
            q = (delta+p) % 2
            if p > a or q > b:
                continue
            u, v = a-p, b-q
            diff = (delta+p*powers[u]-q*powers[v]) // 2
            if diff:
                yield p, (u, v, diff)

    @cache
    def longest(a, b, delta):
        # Either the budget sum falls, or the nonzero difference halves.
        return max((1 + longest(*nxt) for _, nxt in next_states(a, b, delta)),
                   default=0)

    current = (d, d, -powers[d])
    t = longest(*current)
    pair = Pair()
    for remaining in reversed(range(t)):
        parity, current = next((p, nxt) for p, nxt in next_states(*current)
                               if longest(*nxt) == remaining)
        pair = pair.extend(1, parity)
    states = longest.cache_info().currsize
    longest.cache_clear()
    x = pair.x or 1 << t
    left, right = labels(t, x), labels(t, x+1)
    if left == right or max(left[1], right[1]) > d or t >= horizon(d):
        raise ArithmeticError("invalid longest-path witness")
    return Deadline(d, t+1, horizon(d), states, x)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("budget", type=int, help="last d in the table, e.g. 12")
    args = parser.parse_args()
    if args.budget < 0:
        parser.error("negative budget")
    print(*Deadline._fields)
    for d in range(args.budget+1):
        print(*threshold(d))


if __name__ == "__main__":
    main()

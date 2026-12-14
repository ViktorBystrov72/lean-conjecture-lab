"""Read the shortcut count and verify the inverse-offset bounds with integers."""

from __future__ import annotations

from argparse import ArgumentParser
from bisect import bisect_right
from collections import deque
from fractions import Fraction
from functools import lru_cache
from typing import Iterator, NamedTuple

from verify_delay import Clock, Cycle, check
from verify_joint import ternary
from verify_residue import _cycle, prefix, slot

Q = 216
SIZE = 8 * Q
SCALE = 1_000_000


def abscissa(i: int) -> int:
    return (Q + i % Q) << (1 + i // Q)


@lru_cache(maxsize=1)
def certificate() -> tuple[int, ...]:
    """The least nonnegative supersolution on a grid of lower bounds."""
    xs = [abscissa(i) for i in range(SIZE)]
    left = [bisect_right(xs, max(2*Q, (2*x-Q)//3)) - 1 for x in xs]
    pay = [max(0, 7*Q-2*x)*SCALE for x in xs]
    roof = [27*Q*SCALE//(4*(x+Q)) + 1 for x in xs[-Q:]]
    cost = [0]*SIZE
    for _ in range(2000):
        right = cost[Q:] + roof
        updated = [(3*Q*(x + cost[j]) + z + 6*Q - 1)//(6*Q)
                   for x, j, z in zip(right, left, pay)]
        if updated == cost:
            return tuple(cost)
        cost = updated
    raise ArithmeticError("no supersolution found within 2000 iterations")


def table() -> str:
    cells = certificate()
    groups = []
    for start in range(0, SIZE, 36):
        parts = [", ".join(map(str, cells[i:i+9])) for i in range(start, start+36, 9)]
        groups.append("[" + ",\n    ".join(parts) + "]")
    return "[ " + ",\n  ".join(groups) + " ]"


def paid(k: int, a: int = 2, b: int = 1) -> int:
    """Compute 6**k * b * B_k(a/b) exactly."""
    if k < 0 or b <= 0 or a < 2*b:
        raise ValueError("require k >= 0, b > 0 and a >= 2*b")
    if k == 0:
        return 0
    return (3 * paid(k-1, 2*a, b) + paid(k-1, max(6*b, 2*a-b), 3*b)
            + 6**(k-1) * max(0, 7*b-2*a))


def cap() -> Fraction:
    """Upper bound using the same five rounded partial sums as in Lean."""
    lower = [10000 * paid(k) // 6**k for k in range(15, 20)]
    weights = [208, 132, 249, 437, 3666]
    return Fraction(sum(w * (29100-c) for w, c in zip(weights, lower)), 10**8)


def shadow(x: int, budget: int) -> int | None:
    """First positive return to or below 2 along the branches of the source."""
    check(x, budget)
    a, b = 2, 1
    for k in range(1, budget + 1):
        if x % 2:
            x = 3*x + 1
            a = 3*a + b
        x //= 2
        b *= 2
        if a <= 2*b:
            return k
    return None


def extension() -> tuple[int, int]:
    """Direct check of the extra interval, independent of subtree pruning."""
    last = (0, 0)
    for x in range(2**21 + 1, 3*2**20, 2):
        k = shadow(x, 257)
        if k is None:
            raise AssertionError(f"unresolved auxiliary motion at {x}")
        last = max(last, (k, -x))
    return last[0], -last[1]


def index(x: int, time: int, y: int) -> int:
    """Position of the leading ternary digit of the rescaled square."""
    check(x, time)
    check(y, time)
    return ternary((y << time)**2 // x**2)


def readings(x: int, budget: int) -> Iterator[int]:
    """Use only the two endpoints and the current shortcut time."""
    check(x, budget)
    y = x
    for s in range(budget + 1):
        yield index(x, s, y)
        y = (3*y+1)//2 if y % 2 else y//2


class Outcome(NamedTuple):
    onset: int | None
    result: Clock | Cycle | None


def decode(x: int, budget: int) -> Outcome:
    """Require four further readings after the first odd position.

    An incomplete trace never certifies escape. On a nontrivial cycle,
    replay the input prefix to return the repeated vertex and its period.
    """
    recent = deque(maxlen=4)
    onset = None
    d = 0
    for s, r in enumerate(readings(x, budget)):
        recent.append(r)
        if onset is None:
            if r % 2:
                onset = s
                d = recent[0] // 2
        elif s == onset + 4:
            if r % 2:
                return Outcome(onset, _cycle(x, onset))
            return Outcome(onset, Clock(slot(x, d), d))
    return Outcome(onset, None)


def from_visit(x: int, s: int) -> Clock:
    """Given a visit to 1, decide between two adjacent counts."""
    y, r = prefix(x, s)
    if y != 1:
        raise ValueError("the supplied time is not a shortcut visit to 1")
    lo, hi = 0, r
    while lo < hi:
        j = (lo + hi) // 2
        if (x * 3**j) << (2*r) <= 1 << (s + 2*j):
            hi = j
        else:
            lo = j + 1
    d = lo if prefix(x, slot(x, lo))[1] <= lo else lo + 1
    return Clock(slot(x, d), d)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("starts", type=int, nargs="*")
    parser.add_argument("--budget", type=int, default=1000)
    parser.add_argument("--cells", action="store_true")
    parser.add_argument("--bounds", action="store_true")
    args = parser.parse_args()
    if args.cells:
        print(table())
    if args.bounds:
        print("grid root", certificate()[0], "/", SCALE)
        print("partial sums", [paid(k) for k in range(15, 20)])
        print("cap", cap())
        print("latest auxiliary return in the extra interval", extension())
    for x in args.starts:
        s, result = decode(x, args.budget)
        print(f"{x} onset={s} result={result}", end="")
        if isinstance(result, Clock):
            print(f" ordinary={result.time}")
        elif result is None:
            print(" pending")
        else:
            print()


if __name__ == "__main__":
    main()

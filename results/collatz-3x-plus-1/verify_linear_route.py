"""Exact witnesses for linear-routing.md.

The small seed uses just two inverse exponents at precision b = 1 or 2.
The general existence proof in Lean does not need a search for its word.
"""

from __future__ import annotations

from argparse import ArgumentParser
from typing import NamedTuple

from verify_route import Route, first, window


class Region(NamedTuple):
    low: int
    high: int
    count: int


class Center(NamedTuple):
    scale: int
    odd: int
    time: int
    low: int
    high: int


def band(b: int, d: int, q: int) -> Region:
    """Inclusive times and guaranteed number of paths per residue."""
    if b not in (1, 2) or d < 2 or not 1 <= q <= 8:
        raise ValueError("need b = 1 or 2, d >= 2, and 1 <= q <= 8")
    period = 2*3**(b+1)
    return Region(period+4+(6*q+2)*(d-2),
                  217-period+(109-6*q)*(d-2), (2*q)**(d-2))


def unrank(z: int, b: int, r: int, d: int, t: int, q: int, index: int) -> Route:
    """Construct one path, reading the least significant base-2q digit first."""
    lo, hi, count = band(b, d, q)
    if z <= 0 or z % 3 == 0 or not 0 <= r < 3**b:
        raise ValueError("need a positive target prime to three and a reduced residue")
    if not lo <= t <= hi or not 0 <= index < count:
        raise ValueError("time or index outside the band")
    v, time = z, t
    word = []
    for left in range(d-1, 1, -1):
        index, choice = divmod(index, 2*q)
        s = max(2, time-band(b, left, q).high-1) + 6*(choice//2)
        # Exactly two exponents yield an integral unit among these six.
        e, v = [(e, ((v << e)-1)//3) for e in range(s+1, s+7)
                if (v << e) % 9 in (4, 7)][choice % 2]
        word.append(e)
        time -= e
    # A seed has 9*y + 3 + 2**k = 2**time*v, with forward gaps k, time-k.
    target = ((v << time)-9*r-3) % 3**(b+2)
    for k in range(max(2, time-108), min(108, time-3)+1):
        if (1 << k) % 3**(b+2) == target:
            y = ((v << time)-3-(1 << k))//9
            if y % 3**b != r or not first(y, z, t, d):
                raise ArithmeticError("incorrect endpoint or first arrival")
            return Route(y, tuple(word+[time-k, k]))
    raise ArithmeticError("incomplete seed period")


def center(x: int, z: int) -> Center:
    """Choose the common clocks, independent of the starting residue."""
    if z <= 0 or z % 3 == 0 or x < 8*z:
        raise ValueError("need z > 0 prime to three and x >= 8*z")
    k = ((x//z).bit_length()-4)//5
    d = 12*k
    a = 3**d*x
    t = ((4*a-1)//(3*z)).bit_length()
    if z << t >= 2*a:
        d += 1
        t += 1
    lo, hi = window(d, t, z)
    return Center(k, d, t, lo, hi)


def missed(n: int, x: int, budget: int, r: int) -> list[int]:
    """Count aligned blocks in (x, 2*x) with no visit to 1 by the deadline.

    The scan takes O(x*(budget+1)) ordinary steps in the worst case.
    """
    if min(n, x, budget) < 0 or not 0 <= r < 1 << n:
        raise ValueError("need nonnegative arguments and a reduced residue")

    def late(y: int) -> bool:
        for _ in range(budget):
            if y == 1:
                return False
            y = 3*y+1 if y % 2 else y//2
        return y != 1

    width = 1 << n
    start = x+1+(r-x-1) % width
    return [a for a in range(start, 2*x-width+1, width)
            if all(late(y) for y in range(a, a+width))]


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--route", nargs=7, type=int,
                      metavar=("Z", "B", "R", "D", "T", "Q", "INDEX"))
    mode.add_argument("--center", nargs=2, type=int, metavar=("X", "Z"))
    mode.add_argument("--missed", nargs=4, type=int, metavar=("N", "X", "BUDGET", "R"))
    args = parser.parse_args()
    if args.route:
        z, b, r, d, t, q, index = args.route
        print(band(b, d, q))
        print(unrank(z, b, r, d, t, q, index))
    elif args.center:
        print(center(*args.center))
    else:
        result = missed(*args.missed)
        print("blocks", len(result), "first", result[0] if result else None)
        print("passes", len(result)**71 <= args.missed[1])


if __name__ == "__main__":
    main()

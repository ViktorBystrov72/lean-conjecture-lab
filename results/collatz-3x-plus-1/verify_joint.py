"""Integer clock windows and rational checks for distinct Collatz paths."""

from __future__ import annotations

from argparse import ArgumentParser
from fractions import Fraction
from typing import Iterable, NamedTuple

from verify_delay import Clock, check
from verify_residue import slot, upper_sum


class Reading(NamedTuple):
    guess: int
    shortcuts: int
    endpoint: int
    odd: int
    prediction: int
    high_simple: bool


def ternary(n: int) -> int:
    """Floor of log base three, evaluated by comparing integers."""
    if n < 1:
        raise ValueError("require a positive input")
    lo, hi = 0, n.bit_length()
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if 3**mid <= n:
            lo = mid
        else:
            hi = mid
    return lo


def reading(x: int, j: int) -> Reading:
    """Check the hypotheses only on the inputs, leaving the endpoint free."""
    s = slot(x, j)
    y, odd = x, 0
    seen = set()
    high = True
    for _ in range(s):
        if y < 16384 or y in seen:
            high = False
        seen.add(y)
        if y % 2:
            y = 3 * y + 1
            odd += 1
        y //= 2
    return Reading(j, s, y, odd, j + ternary(2 * y), high)


def clocks(a: int, b: int, odd: int) -> Clock:
    """Decode from products of sources and targets under the joint bound."""
    check(a, odd)
    check(b, odd)
    scaled = a * 3**odd
    t = ((scaled - 1) // b).bit_length()
    ordinary = ((a * 6**odd - 1) // b).bit_length()
    if not scaled <= b << t < 2 * scaled or t + odd != ordinary:
        raise ValueError("the joint clock window is impossible")
    return Clock(t, odd)


def passes(periods: Iterable[Clock], *, without_one: bool) -> bool:
    """Necessary aggregate tests only. No assumption that these laps exist."""
    t, u = 0, 0
    for p, d in periods:
        if not 0 < d <= p:
            raise ValueError("require positive counts with odd count at most period")
        t, u = t + p, u + d
    if not 3**u <= 2**t < 2 * 3**u:
        return False
    return not without_one or 2**(t + 1) < 3**(u + 1)


def fee(x: int, k: int) -> Fraction:
    """Charge for the current input with k more steps after it."""
    check(x + 1, k)
    if not x % 2:
        return Fraction()
    y = (3 * x + 1) // 2
    bits = []
    for _ in range(k):
        bits.append(y % 2)
        y = (3 * y + 1) // 2 if y % 2 else y // 2
    r = Fraction(2)
    for bit in reversed(bits):
        r = max(Fraction(2), (2 * r - 1) / 3) if bit else 2 * r
    return max(Fraction(), (7 - 2 * r) / 3)


def row(q: int, p: int, a: int) -> Fraction:
    return sum((Fraction(p, x - 2) for x in range(3 * q * p + a, 6 * q * p, p)
                if x % 3), Fraction())


def constants() -> tuple[Fraction, Fraction]:
    """Recompute the five potential bounds and the combined total."""
    weights = (3666, 4103, 4352, 4484, 4692)
    bounds = (80420, 85300, 90400, 96100, 102080)
    previous = 0
    cap = Fraction()
    for i, (w, b) in enumerate(zip(weights, bounds)):
        q, k = 2**i, 18 - i
        ds = range(3 * q, 6 * q, 3)
        lower = sum(Fraction(1, d + 2) + Fraction(1, d + 3) for d in ds)
        upper = Fraction(10001, 10000) * sum(Fraction(1, d) + Fraction(1, d + 1) for d in ds)
        if i < 4 and lower < Fraction(w, 10000):
            raise AssertionError((q, lower))
        if i == 4 and upper > Fraction(w, 10000):
            raise AssertionError((q, upper))
        if upper_sum(k) > b * 2**k:
            raise AssertionError((k, b))
        cap += Fraction(w - previous, 10000) * Fraction(b, 100000)
        previous = w
    high = Fraction(38853, 100000) + Fraction(258, 16382) + Fraction(2, 8190)
    return cap, high


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--read", nargs=2, type=int, action="append", metavar=("START", "GUESS"))
    parser.add_argument("--constants", action="store_true")
    args = parser.parse_args()
    if args.constants:
        cap, high = constants()
        print(f"total {cap} = {float(cap):.9f}, high bound {high} = {float(high):.9f}")
    for x, j in args.read or []:
        r = reading(x, j)
        print(x, r)
        if r.high_simple and r.odd != r.prediction:
            raise AssertionError(r)


if __name__ == "__main__":
    main()

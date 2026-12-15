"""Positive series with a rigorous decimal enclosure for the constant."""

from fractions import Fraction as F
from math import comb, e, factorial, isqrt, sqrt


def middle(m):
    return F(
        sum((-1) ** i * comb(2 * m, i) * (m - i) ** (2 * m - 1) for i in range(m)),
        factorial(2 * m - 1),
    )


def endpoints(n, scale):
    lo = F(isqrt(2 * scale**2) - scale, scale)
    hi = lo + F(1, scale)
    low = sum(lo**m * middle(m) / m for m in range(1, n + 1)) / 2
    high = sum(hi**m * middle(m) / m for m in range(1, n + 1)) / 2 + hi ** (n + 1) / (
        2 * (n + 1) * (1 - hi)
    )
    return low, high


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this check without Python optimization (-O or -OO).")
    n = 54
    lo, hi = endpoints(n, 10**26)
    lower = 244754474171874434
    assert lower < lo * 10**18 < hi * 10**18 < lower + 1
    print("C times 10^18 is between", lower, "and", lower + 1)
    c = (1 + sqrt(2)) / e
    print("C =", float(lo), "c =", c, "c C =", float(lo) * c)
    print("m=1:10", [str(middle(m)) for m in range(1, 11)])

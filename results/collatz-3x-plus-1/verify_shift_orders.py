"""Rational comparisons in shift-orders.md, valid also under python -O.

The moment bound itself is checked by verify_reciprocal_score.py.
All comparisons here use the rounded constants from the paper.
"""

from fractions import Fraction as F
from math import gcd

P = 217_976_794_617
Q = 137_528_045_312
H = 1 << 71
D = 2_121_888_820
C = F(2784, 4300)
L0 = 8_800_000_000
LO = F(5849, 10_000)
HI = F(585, 1000)


def require(value: bool, name: str) -> None:
    if not value:
        raise ArithmeticError(name)


def factor_bound(t: int) -> F:
    """Strict lower bound on distinct factors of length t + 42."""
    z = sum(F(H, 86 * 3**j) for j in range(t, t + 43))
    a = sum(F(1, i) for i in range(1, 14)) - 1
    result = (3*D - z*Q/14) / (C + z*a)
    require(result > L0, "padding threshold")
    return result


def mismatch_bound(order: int, t: int) -> int:
    require(Q % order == 0, "shift order")
    n = Q // order
    return (factor_bound(t) - n) // (t+42) + 1


def groups(order: int, blocks: int) -> None:
    """Use an upper bound on the total length for each active count."""
    require(Q % order == 0, "small order")
    n = Q // order
    w = LO * 9_830_000_000 / n
    c = HI - w
    v = HI / (1+HI)
    for m in range(1, blocks + 1):
        s = sum((1+HI)**j for j in range(blocks-m+1))
        remainder = max(0, w - (m-1)*v*c)
        length = m*c - w + (s-1)*(c-remainder)
        require(w > m*v*c or length < 1, f"order {order}, active {m}")
    print(f"order {order}: at least {2*(blocks+1)} mismatches")


def main() -> None:
    require(gcd(P, Q) == 1, "coprimality")
    require([r for r in range(2, 14) if Q % r == 0] == [2, 4, 7, 8],
            "all orders below fourteen")
    require(2**15849 < 3**10000 < 2**15850, "logarithm of three")
    require(Q*H < 2**1000, "high states")
    require(3*D > 1+C*9_831_000_000+42*12+12*8*1002, "prefix length")
    require(LO*(1_000_000-12) > 12*1002, "prefix slack")
    for r, t, lower in [(14, 53, 89_406), (16, 49, 13_496_934)]:
        require(mismatch_bound(r, t) == lower, "large order bound")
        print(f"order at least {r}: at least {lower} mismatches")
    for r, limit in [(4, 2), (7, 4), (8, 5)]:
        groups(r, limit)
    print("all checks passed")


if __name__ == "__main__":
    main()

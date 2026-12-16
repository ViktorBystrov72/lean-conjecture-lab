#!/usr/bin/env python3
"""Arithmetic control for the half-period exclusion.

Everything is exact: integers and fractions.Fraction only, no floating point.
Logarithms are bounded with the atanh series (60 terms), which gives rigorous
lower and upper rational bounds for ln 2 and ln(3/2).

Checks are explicit conditions (never bare assert), so they still run under
python -O.

Standard library only.
"""

from fractions import Fraction
import sys

H = 1 << 71
D = 2121888820
P = 217976794617
Q = 137528045312
N = Fraction(Q, 2)
HALF_P = Fraction(P, 2)
LAM = 1000
ELL = 1002
C0 = Fraction(5849, 10000)
C1 = Fraction(585, 1000)
EPS = Fraction(1, 10 ** 15)
BBIG = 10 ** 9
CST = Fraction(4, 5)
K7 = 7900000000

FAILURES = []


def check(name, condition):
    """Explicit check: survives python -O."""
    if not condition:
        FAILURES.append(name)
    print("%-52s %s" % (name, "ok" if condition else "FAIL"))
    return bool(condition)


def dec(x, digits=12):
    """Exact decimal rendering of a Fraction (integer arithmetic only)."""
    neg = x < 0
    x = -x if neg else x
    ip = x.numerator // x.denominator
    rem = x - ip
    frac = (rem.numerator * (10 ** digits) // rem.denominator) if rem else 0
    return ("-" if neg else "") + "%d.%0*d" % (ip, digits, frac)


def atanh_bounds(x, terms=60):
    """Rational bounds (lo, hi) for ln(x) via ln x = 2*atanh((x-1)/(x+1))."""
    z = Fraction(x - 1, x + 1)
    z2 = z * z
    term = z
    total = Fraction(0)
    for k in range(terms):
        total += term / (2 * k + 1)
        term *= z2
    lo = 2 * total
    hi = lo + 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z2))
    return lo, hi


def floor_log2_3(k):
    """largest f with 2**f <= 3**k < 2**(f+1) (exact integer comparisons)."""
    if k >= 0:
        p = 3 ** k
        f = p.bit_length() - 1
        if not (2 ** f <= p < 2 ** (f + 1)):
            raise ArithmeticError("floor_log2_3(%d)" % k)
        return f
    m = -k
    q = 3 ** m
    g = q.bit_length()
    if not (2 ** (g - 1) < q <= 2 ** g):
        raise ArithmeticError("floor_log2_3(%d)" % k)
    return -g


def main():
    # --- logarithms -------------------------------------------------
    ln2_lo, ln2_hi = atanh_bounds(2)
    ln32_lo, ln32_hi = atanh_bounds(Fraction(3, 2))
    ln3_lo = ln2_lo + ln32_lo
    ln3_hi = ln2_hi + ln32_hi

    g_lo = P * ln2_lo - Q * ln3_hi
    g_hi = P * ln2_hi - Q * ln3_lo
    Hg_lo, Hg_hi = H * g_lo, H * g_hi
    check("d < H*g < d+1", Hg_lo > D and Hg_hi < D + 1)
    tau_lo = g_lo / ln2_hi
    tau_hi = g_hi / ln2_lo
    check("0 < tau = g/ln2 < 1", tau_lo > 0 and tau_hi < 1)
    beta_lo = ln32_lo / ln2_hi
    beta_hi = ln32_hi / ln2_lo
    check("0.5849 < beta = log2(3/2) < 0.585", beta_lo > C0 and beta_hi < C1)
    check("H*q < 2**lambda", H * Q < (1 << LAM))
    print("")

    # --- local table around r = 0 -----------------------------------
    V = {}
    C = {}
    for r in range(-4, 5):
        V[r] = Fraction(3) ** r * Fraction(2) ** (-floor_log2_3(r))
        C[r] = 1 / V[r]
    margin_ok = True
    for r in range(-4, 5):
        if r == 0:
            continue
        if not (1 + EPS < V[r] and V[r] * (1 + EPS) < 2):
            margin_ok = False
    check("1+eps < V_r < 2/(1+eps) for r = -4..-1, 1..4", margin_ok)
    check("(1 + 1/(3H))**4 < 1+eps", (1 + Fraction(1, 3 * H)) ** 4 < 1 + EPS)

    B = {}
    for u in range(5):
        B[u] = sum((C[i - u] for i in range(5)), Fraction(0))
    check("(1+eps)*max_u B_u < 4", (1 + EPS) * max(B.values()) < 4)
    check("B[0] == 319/81 == max_u B[u]",
          B[0] == Fraction(319, 81) and max(B.values()) == B[0])
    for u in range(5):
        print("B_u[%d] = %s" % (u, B[u]))
    print("")

    # --- half-period quantities -------------------------------------
    check("n/(2+c1) - ell > lambda", N / (2 + C1) - ELL > LAM)

    B46 = Fraction(46, 10) * BBIG
    check("(4/5)*7900000000 + 11 < 3d", CST * K7 + 11 < 3 * D)
    check("c0*(7900000000-2) - 2*ell > 4.6B", C0 * (K7 - 2) - 2 * ELL > B46)
    check("((1-c1)n + 2*4.6B)/(1+c1) > 23B",
          ((1 - C1) * N + 2 * B46) / (1 + C1) > 23 * BBIG)
    check("c1*n - 2*4.6B < 32B", C1 * N - 2 * B46 < 32 * BBIG)
    check("n/(2+c1) + 4.6B > 31B", N / (2 + C1) + B46 > 31 * BBIG)
    check("(1-(1+c1)c1)n + (3+2c0)*4.6B > 24B",
          (1 - (1 + C1) * C1) * N + (3 + 2 * C0) * B46 > 24 * BBIG)
    check("(1-c1^2)n + 2(1+c0)*4.6B > 59B",
          (1 - C1 ** 2) * N + 2 * (1 + C0) * B46 > 59 * BBIG)
    check("p/2 - 23B - 4.6B - 24B < 59B",
          HALF_P - 23 * BBIG - B46 - 24 * BBIG < 59 * BBIG)
    check("4 + (2c1-1)n - 3*4.6B < 0", 4 + (2 * C1 - 1) * N - 3 * B46 < 0)
    print("4.6B    = %s" % dec(B46))
    print("")
    if FAILURES:
        print("FAILED CHECKS: %d" % len(FAILURES))
        for f in FAILURES:
            print("  - %s" % f)
        return 1
    print("all checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""A certificate for joint shift bounds (past length 48, tail length 9, K = 43).

The dynamic program of verify_reciprocal_score is reused through import
(C_of, B_of, EPS, qprime); only R2 and R3 of the shift-packing computation
are kept here.  Everything is exact: integers and fractions.Fraction only,
no floating point, standard library only.  All checks are explicit conditions
(never bare assert), so the script still runs under python -O.

Objects:
    C_v   = 2^floor(v log2 3) / 3^v                    (from C_of)
    B(l)  = max_{0 <= u < l} sum_{j=0..l-1} (1+eps) C_{j-u}, B(0) = 0
    z     = H / (2 * 3^48)
    R2    = [(1+eps)( max_{0<=u<42} sum_{j=0..41} (42-j) C_{j-u}
                      + max_{0<=u<42-J} sum_{j=0..41-J} (42-J-j) C_{u-j} )
              + z * sum_{j=1..J} (43-j) b^j] / 43 / 42
    R3    = max_{l=1..41} [ B(max(0,l-J)) + z sum_{j=1..min(l,J)} b^j ] / l
    X     = 2^(3K) + Qp/N  with Qp the rational produced by qprime
    J200  = minimal integer with X^200 < 2^J200
    C     = J200 / (5 K 200),  eta = 1/(5 K .693),  c = C - eta
    T     = 48 c + 3 z / 2,  F(A) = (3 d - eta N - c A) / T

The found J200 and the integer floors are frozen below as expected values.
"""

from fractions import Fraction
import sys
from decimal import Decimal, getcontext

from verify_reciprocal_score import C_of, B_of, EPS, qprime

K = 43
J = 9
T_T = 48
H = 1 << 71
D = 2121888820
Q = 137528045312
N = 10000000000
B_RATE = Fraction(1501, 1000)         # b
LN2_APPROX = Fraction(693, 1000)      # .693, read as an exact decimal
BOUND_R2 = Fraction(636, 1000)
BOUND_R3 = Fraction(622, 1000)
BOUND_C = Fraction(636, 1000)

EXPECT_J200 = 27773
EXPECT_FLOORS = {
    "F(q/14)/(1-1/14)": 690533,
    "F(q/16)/(1-1/16)": 27951535,
    "F(q/28)/(1-1/28)": 106705543,
    "F(q/56)/(1-1/56)": 156821730,
    "F(1792)": 205148015,
    "F(1)": 205148053,
    "(7u/6)[F(q/(7u))-(1-1/u)s_u] u=2": 1496148,
    "(7u/6)[F(q/(7u))-(1-1/u)s_u] u=4": 480174911,
    "(7u/6)[F(q/(7u))-(1-1/u)s_u] u=8": 1437532381,
    "(u/(u-1))[7F(q/(7u))-6*11] u=2": 8976801,
    "(u/(u-1))[7F(q/(7u))-6*11] u=4": 960349804,
    "(u/(u-1))[7F(q/(7u))-6*11] u=8": 1232170662,
}

FAILURES = []
LINES = []


def check(name, condition):
    """explicit check: survives python -O"""
    if not condition:
        FAILURES.append(name)
    return bool(condition)


def show(text):
    LINES.append(text)


def dec(x, digits=12):
    """decimal rendering for reading only"""
    getcontext().prec = digits
    return str(Decimal(x.numerator) / Decimal(x.denominator))


def b_of(k):
    """B(k) with B(0) = 0"""
    if k <= 0:
        return Fraction(0)
    return B_of(k)[0]


def report(label, value):
    """floor of a quantity, plus the next strict comparison"""
    n = value.numerator // value.denominator
    check("%s >= its floor" % label, value >= n)
    check("%s < floor + 1" % label, value < n + 1)
    check("%s has the expected floor" % label,
          EXPECT_FLOORS[label] == n)
    show("  %-40s = %-20s floor = %d" % (label, dec(value), n))
    return n


def main():
    # --- R2 and R3 ----------------------------------------------------
    s_first = max(sum((42 - j) * C_of(j - u) for j in range(42))
                  for u in range(42))
    s_second = max(sum((42 - J - j) * C_of(u - j) for j in range(42 - J))
                   for u in range(42 - J))
    z = Fraction(H, 2 * 3 ** T_T)
    w_sum = sum((43 - j) * B_RATE ** j for j in range(1, J + 1))
    r2 = ((1 + EPS) * (s_first + s_second) + z * w_sum) / 43 / 42
    r3 = None
    for l in range(1, 42):
        val = (b_of(max(0, l - J))
               + z * sum((B_RATE ** j for j in range(1, min(l, J) + 1)),
                         Fraction(0))) / l
        if r3 is None or val > r3:
            r3 = val
    show("Decimals are rounded for display. All checks use exact fractions.")
    show("")
    show("=== R2 and R3 (t = 48, J = 9, K = 43) ===")
    show("  R2 = %s   (< .636 : %s)" % (dec(r2), r2 < BOUND_R2))
    show("  R3 = %s   (< .622 : %s)" % (dec(r3), r3 < BOUND_R3))
    check("R2 < .636", r2 < BOUND_R2)
    check("R3 < .622", r3 < BOUND_R3)
    show("")

    # --- the new row and J200 ------------------------------------------
    num, den, ntri = qprime(K, Fraction(1), N)
    qp = Fraction(num, den)
    x = Fraction(1 << (3 * K), 1) + qp / N
    y = x ** 200
    p, q = y.numerator, y.denominator
    j200 = p.bit_length() - q.bit_length()
    if p >= (q << j200):
        j200 += 1
    check("triples", ntri == 8249)
    show("=== new row (K = 43, M = 1, N = %d) ===" % N)
    show("  triples = %d, Qp = %s" % (ntri, dec(qp, 8)))
    show("  X = 2^(3K) + Qp/N = %s" % dec(x, 15))
    show("  J200 = %d (expected %d)" % (j200, EXPECT_J200))
    check("J200 equals the expected value", j200 == EXPECT_J200)
    check("X^200 < 2^J200", y < Fraction(1 << j200, 1))
    check("X^200 >= 2^(J200-1)", y >= Fraction(1 << (j200 - 1), 1))
    show("")

    # --- c and the F values -------------------------------------------
    cc = Fraction(j200, 5 * K * 200)
    eta = Fraction(1, 1) / (5 * K * LN2_APPROX)
    c = cc - eta
    show("=== constants ===")
    show("  C = J200/(5*K*200) = %s" % dec(cc))
    show("  eta = 1/(5*K*.693) = %s" % dec(eta))
    show("  c = C - eta = %s   (> .636 : %s)" % (dec(c), c > BOUND_C))
    show("  C*N = %s   (> 3d = %d : %s)"
         % (dec(cc * N), 3 * D, cc * N > 3 * D))
    check("c > .636", c > BOUND_C)
    check("C*N > 3d", cc * N > 3 * D)
    show("")

    t_big = T_T * c + 3 * z / 2

    def f_of(a):
        return (3 * D - eta * N - c * a) / t_big

    show("=== floors ===")
    for r in (14, 16, 28, 56):
        report("F(q/%d)/(1-1/%d)" % (r, r), f_of(Fraction(Q, r))
               / (1 - Fraction(1, r)))
    report("F(1792)", f_of(Fraction(1792)))
    report("F(1)", f_of(Fraction(1)))
    for u, s2 in ((2, 6), (4, 10), (8, 18)):
        report("(7u/6)[F(q/(7u))-(1-1/u)s_u] u=%d" % u,
               Fraction(7 * u, 6) * (f_of(Fraction(Q, 7 * u))
                                    - (1 - Fraction(1, u)) * s2))
    for u in (2, 4, 8):
        report("(u/(u-1))[7F(q/(7u))-6*11] u=%d" % u,
               Fraction(u, u - 1) * (7 * f_of(Fraction(Q, 7 * u)) - 6 * 11))
    show("")

    print("\n".join(LINES))
    if FAILURES:
        print("FAILED CHECKS: %d" % len(FAILURES))
        for f in FAILURES:
            print("  - %s" % f)
        return 1
    print("all checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())

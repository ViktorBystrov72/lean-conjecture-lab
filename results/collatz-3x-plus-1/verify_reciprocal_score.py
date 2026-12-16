#!/usr/bin/env python3
"""Independent verifier for four rows of the reciprocal-score computation.

Design notes
------------
* Standard library only; every quantity is an exact Fraction or int.
  No floating point is used anywhere, so the checks are exact.
* The dynamic program is implemented with direct sums (no prefix/suffix
  accumulators) and the upper weights T(d, r) are built with Fraction
  arithmetic and an iterative Taylor series, i.e. a different code path
  from the one under verification.
* Checks are explicit conditions (never bare assert), therefore they still
  run under python -O.
* Logs are bounded with the atanh series (60 terms), which yields rigorous
  rational lower/upper bounds for ln 2 and ln 3.

Sections
  1. logarithm bounds (atanh, 60 terms)
  2. odd-clock table V_r, C_r and the 1+eps margin
  3. B(l) on the odd clock, the quantity D and the two M-estimates
  4. independent recomputation of Q-prime and the strict goals
"""

from fractions import Fraction
import sys

H = 1 << 71
Q = 137528045312
P = 217976794617
D = 2121888820
EPS = Fraction(1, 10 ** 15)
T_SCALE = 10 ** 10
THIRTY_41 = Fraction(30, 41)
BETA_LO = Fraction(5849, 10000)
BETA_HI = Fraction(585, 1000)
C_2863 = Fraction(2863, 4500)
C_2862 = Fraction(2862, 4500)
EXPECT_FLOOR1 = {14: 171247441, 16: 1292145048}
EXPECT_FLOOR2 = {14: 18263885, 16: 140123257}
ROWS = [
    (45, Fraction(16), Q, 2863),
    (45, Fraction(14), Q, 2862),
    (43, Fraction(4, 3), 11647678885, 2776),
    (43, Fraction(4, 3), 8800000000, 2784),
]

FAILURES = []
REPORT = []


def check(name, condition, detail=""):
    """Explicit check: survives python -O."""
    ok = bool(condition)
    if not ok:
        FAILURES.append(name)
    REPORT.append((name, ok, detail))
    return ok


def show(name, value):
    REPORT.append((name, True, value))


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


def section_logs():
    ln2_lo, ln2_hi = atanh_bounds(2)
    ln32_lo, ln32_hi = atanh_bounds(Fraction(3, 2))
    ln3_lo = ln2_lo + ln32_lo
    ln3_hi = ln2_hi + ln32_hi
    check("693/1000 < ln 2", ln2_lo > Fraction(693, 1000))
    check("5*ln2*(1+eps) < 3.466", 5 * ln2_hi * (1 + EPS) < Fraction(3466, 1000))
    check("b0 < beta", ln32_lo > BETA_LO * ln2_hi)
    check("beta < b1", ln32_hi < BETA_HI * ln2_lo)
    g_lo = P * ln2_lo - Q * ln3_hi
    g_hi = P * ln2_hi - Q * ln3_lo
    Hg_lo = H * g_lo
    Hg_hi = H * g_hi
    check("d < H*g", Hg_lo > D)
    check("H*g < d+1", Hg_hi < D + 1)
    check("6365666462 < 3*H*g", 3 * Hg_lo > 6365666462)
    check("3*H*g < 6365666463", 3 * Hg_hi < 6365666463)
    show("ln2 bounds", "%s .. %s" % (dec(ln2_lo), dec(ln2_hi)))
    show("H*g bounds", "%s .. %s" % (dec(Hg_lo), dec(Hg_hi)))


def floor_log2_3(k):
    """largest f with 2^f <= 3^k < 2^(f+1) (exact integer comparisons)."""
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


def V_of(k):
    """V_k = 3^k * 2^(-floor(k log2 3)): the odd-clock value with 1 <= V_k < 2."""
    return Fraction(3) ** k * Fraction(2) ** (-floor_log2_3(k))


def C_of(k):
    return 1 / V_of(k)


def b_of(k):
    """digit of log2(3)-1 at offset k"""
    return floor_log2_3(k + 1) - floor_log2_3(k) - 1


def section_margin():
    worst_lo = None
    worst_hi = None
    bad = 0
    for k in range(-44, 45):
        if k == 0:
            continue
        v = V_of(k)
        if not (1 + EPS < v and v * (1 + EPS) < 2):
            bad += 1
        lo = v - 1
        hi = 2 - v
        if worst_lo is None or lo < worst_lo[0]:
            worst_lo = (lo, k)
        if worst_hi is None or hi < worst_hi[0]:
            worst_hi = (hi, k)
    check("1+eps < V_r < 2/(1+eps) for 0 < |r| <= 44", bad == 0)
    show("min(V_r - 1)", "%s at r=%d" % (dec(worst_lo[0]), worst_lo[1]))
    show("min(2 - V_r)", "%s at r=%d" % (dec(worst_hi[0]), worst_hi[1]))


def B_of(k):
    """B(k) = max_{0<=u<k} sum_{j=0..k-1} (1+eps) * C_{j-u} (direct sums)."""
    best = None
    for u in range(k):
        s = Fraction(0)
        for j in range(k):
            s += (1 + EPS) * C_of(j - u)
        if best is None or s > best[0]:
            best = (s, u)
    return best


def section_B():
    K = 45
    B = {}
    for k in range(1, K + 1):
        B[k] = B_of(k)[0]
    check("B(41) < 30", B[41] < 30)
    mx = max((B[k] - THIRTY_41 * k, k) for k in range(1, 41))
    check("max_{k<=40} (B(k)-(30/41)k) < 0.6", mx[0] < Fraction(6, 10))
    check("max_{k<=40} (B(k)-(30/41)k) < 0.481", mx[0] < Fraction(481, 1000))
    part1 = max((B[l] - Fraction(6, 10) * l, l) for l in range(1, K))
    total = sum((B[l] for l in range(1, K)), Fraction(0))
    part2 = Fraction(2, K) * total - Fraction(6, 10) * (K - 1)
    Dv = max(part1[0], part2)
    check("D < 6.41", Dv < Fraction(641, 100))
    show("B(41)", dec(B[41]))
    show("max(B(k)-(30/41)k), k<=40", "%s at k=%d" % (dec(mx[0]), mx[1]))
    show("D", "%s (part1 %s at l=%d, part2 %s)"
         % (dec(Dv), dec(part1[0]), part1[1], dec(part2)))
    return B, Dv


def section_estimates(Dv):
    for M, cc in ((14, C_2862), (16, C_2863)):
        den = THIRTY_41 * M - Fraction(6, 10)
        lhs1 = Dv + Fraction(1501, 1000) - Fraction(6, 10)
        lhs2 = Dv + Fraction(3752, 1000) - (2 * THIRTY_41 - Fraction(6, 10)) * M
        check("M=%d: D+1.501-0.6 < (30/41)M-0.6" % M, lhs1 < den)
        check("M=%d: D+3.752-(2*(30/41)-0.6)M < 0" % M, lhs2 < 0)
        low1 = (3 * M * D - Q * cc) / den
        low2 = (3 * M * D - Q * cc) / (Fraction(6001, 1000) * M + Fraction(641, 100))
        e1 = EXPECT_FLOOR1[M]
        e2 = EXPECT_FLOOR2[M]
        check("M=%d: %d <= (3Md-qc)/((30/41)M-0.6) < %d" % (M, e1, e1 + 1),
              Fraction(e1) <= low1 < Fraction(e1 + 1))
        check("M=%d: %d <= (3Md-qc)/(6.001M+6.41) < %d" % (M, e2, e2 + 1),
              Fraction(e2) <= low2 < Fraction(e2 + 1))
        show("M=%d c=%s low bounds" % (M, cc),
             "%d and %d (floors)" % (low1.numerator // low1.denominator,
                                     low2.numerator // low2.denominator))
    bval = Fraction(2862 * Q, 100 * 45 * 3 * D)
    check("row (45,14,q,2862): B < 13.741", bval < Fraction(13741, 1000))
    show("row (45,14,q,2862) B", dec(bval))


_TCACHE = {}


def T_of(k, r):
    """Upper integer weight T(k, r) = ceil(10^10*(sum_{v<=32} z^v/v! + 2 z^33/33!)),
    z = (3466/1000)*C_k/2^r, via Fraction arithmetic and an iterative Taylor series."""
    key = (k, r)
    if key in _TCACHE:
        return _TCACHE[key]
    if r >= 40:
        value = T_SCALE + 1
    else:
        z = Fraction(3466, 1000) * C_of(k) * Fraction(1, 2 ** r)
        term = Fraction(1)
        s = Fraction(0)
        for v in range(33):
            s += term                 # z^v / v!
            term = term * z / (v + 1)
        tail = 2 * term              # 2 z^33 / 33!
        total = s + tail
        value = -((-total.numerator * T_SCALE) // total.denominator)
    _TCACHE[key] = value
    return value


def factor_num(K, M, us, tu, ff):
    """Numerator of the factor (1+r)/(1-r^3) rounded UP to a multiple of 10^-10."""
    ts = us + tu
    z = Fraction(3 * K * 2 * ff * 693, 1000) * Fraction(3) ** ts / (Fraction(M) * H * V_of(tu))
    r = 1 / (1 + z + z * z / 2 + z * z * z / 6 + z ** 4 / 24)
    fac = (1 + r) / (1 - r ** 3)
    return -((-fac.numerator * T_SCALE) // fac.denominator)


def qprime(K, M, N):
    """Recompute Q-prime with direct sums; return (numerator, denominator, #triples)."""
    fcache = {}
    acc = 0
    ntri = 0
    den10 = 10 ** (10 * K)
    for u in range(K):
        wu0 = T_of(0, 0)
        f = [0] * (K + 1)
        f[0] = 1
        fv = [None] * (u + 1)
        fv[u] = f
        for j in range(u - 1, -1, -1):
            bj = b_of(j - u)
            row = [T_of(j - u, r) for r in range(K + 1)]
            nf = [0] * (K + 1)
            for r in range(K + 1):
                lim = r + bj
                if lim > K:
                    lim = K
                s = 0
                for a in range(lim + 1):
                    s += f[a]
                nf[r] = row[r] * s
            f = nf
            fv[j] = f
        g = [0] * (K + 1)
        g[0] = 1
        gv = [None] * K
        gv[u] = g
        for j in range(u + 1, K):
            bprev = b_of(j - 1 - u)
            row = [T_of(j - u, r) for r in range(K + 1)]
            ng = [0] * (K + 1)
            for r in range(K + 1):
                lo = r - bprev
                if lo < 0:
                    lo = 0
                s = 0
                for a in range(lo, K + 1):
                    s += g[a]
                ng[r] = row[r] * s
            g = ng
            gv[j] = g
        pref = [1] * (K + 1)
        for j in range(K):
            pref[j + 1] = pref[j] * T_of(j - u, 1)
        suff = [1] * (K + 1)
        for j in range(K - 1, -1, -1):
            suff[j] = suff[j + 1] * T_of(j - u, 1)
        for s in range(u + 1):
            fs = fv[s][0]
            if fs == 0:
                continue
            for t in range(u, K):
                if t < K - 1 and b_of(t - u) != 1:
                    continue
                gt = gv[t][0]
                if gt == 0:
                    continue
                ff = 2 if t < K - 1 else 1
                zkey = (u - s, t - u, ff)
                if zkey not in fcache:
                    fcache[zkey] = factor_num(K, M, zkey[0], zkey[1], zkey[2])
                Z = wu0 * fs * gt * pref[s] * suff[t + 1]
                acc += Z * fcache[zkey]
                ntri += 1
    return acc, den10 * T_SCALE, ntri


def section_rows():
    for (K, M, N, J20_target) in ROWS:
        num, den, ntri = qprime(K, M, N)
        Qp = Fraction(num, den)
        X = Fraction(1 << (3 * K), 1) + Qp / N
        check("row K=%d M=%s N=%d: (2^(3K)+Q/N)^20 < 2^%d" % (K, M, N, J20_target),
              X ** 20 < Fraction(1 << J20_target, 1))
        J = 3 * K + 1
        while X >= Fraction(1 << J, 1):
            J += 1
        J20 = 20 * (3 * K) + 1
        while X ** 20 >= Fraction(1 << J20, 1):
            J20 += 1
        check("row K=%d M=%s: minimal J20 equals %d" % (K, M, J20_target), J20 == J20_target)
        check("row K=%d M=%s: admissible triple count" % (K, M),
              ntri == (9427 if K == 45 else 8249))
        show("row K=%d M=%s N=%d" % (K, M, N), "J=%d J20=%d triples=%d" % (J, J20, ntri))


def main():
    section_logs()
    section_margin()
    B, Dv = section_B()
    section_estimates(Dv)
    section_rows()
    width = max(len(n) for n, _, _ in REPORT)
    print("=" * (width + 40))
    print("independent verification (exact rational arithmetic)")
    print("=" * (width + 40))
    for name, ok, detail in REPORT:
        line = "%-*s  %s" % (width, name, "ok" if ok else "FAIL")
        if detail != "":
            line += "   " + str(detail)
        print(line)
    print("-" * (width + 40))
    if FAILURES:
        print("FAILED CHECKS: %d" % len(FAILURES))
        for f in FAILURES:
            print("  - %s" % f)
        return 1
    print("all checks passed")
    return 0


if __name__ == "__main__":
    sys.exit(main())

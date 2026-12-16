#!/usr/bin/env python3
"""Refined certified upper bound for Q_50(-1) (fixed H, no search).

Upper dynamics on the states m = 1..H with H = 10000,
D = 2^60, q_0(m) = D, and for k = 1..50

    q_k(m) = sum_{g >= 1, 3 | (2^g m + 1)} 2^(1-g) * q_{k-1}((2^g m + 1)/3).

Refinements used here:
  * every sum over g is truncated at g < 50;
  * the remaining geometric progression (admissible g in steps of 2, ratio 1/4)
    is closed exactly: in the main dynamics with the previous bound 3D/2 for
    the children, i.e. 2^(2-g) * D with g the first admissible exponent in the
    tail;
  * children with argument a > H are not bounded by the crude 3D/2 any more.
    Instead a residue table for r = 7 is tabulated by the same dynamics on
    m mod 3^i (i = 0..7), where the argument (2^g a + 1)/3 only has to be
    reduced mod 3^(i-1).  The table tail (g >= 50) uses the crude 2^r * D
    multiplied by the geometric factor (4/3) 2^(1-g).
    A child a > H at remaining depth j = k-1 is bounded by
        Q_j(a mod 3^j)                 if j <= r,
        (3/2) * min_{i<=r} Q_i(a mod 3^i)   if j > r,
    the latter being constant for all j >= r.

Claim certified here (all comparisons are exact rational ones):
    max_{1 <= k <= 50} q_k(1)/D  <  917/625,
    q_50(1)/D + sum_{n>=51} (16 n(n+1)+1) (2/3)^n  <  917/625.

Standard library only; no search over parameters, no private paths; run it
without -O.
"""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("assertions are disabled: run this file without -O")

H = 10000
D = 1 << 60
R = 7
K = 50
GMAX = 50                  # sums over g are truncated at g < GMAX
TARGET = F(917, 625)       # 1.4672

def ceil_frac(x):
    x = F(x)
    return -((-x.numerator)//x.denominator)

def residue_table(r_depth):
    """Q[i][m] = upper value of Q_i(m mod 3^i), i = 0..r_depth (integers)"""
    Q = [[D]]
    for i in range(1, r_depth + 1):
        prev = Q[i-1]; n = 3**i; cur = [0]*n
        for m in range(n):
            if m % 3 == 0:
                continue                      # no admissible g
            g = 1 if m % 3 == 1 else 2
            s = 0
            while g < GMAX:
                a = (((1 << g)*m + 1)//3) % (3**(i-1))
                s += -((-prev[a]) // (1 << (g-1)))          # ceil(2^(1-g) Q_{i-1})
                g += 2
            gT = 50 if m % 3 == 2 else 51
            s += ceil_frac(F(4, 3)*(1 << (r_depth + 1 - gT + 60)))   # crude 2^r * D
            cur[m] = s
        Q.append(cur)
    return Q

def build_plan(h_max, r_depth, Q):
    """in-range children, out-of-range contributions per depth and constant"""
    inr = [[] for _ in range(h_max + 1)]
    outr = [[] for _ in range(h_max + 1)]
    for m in range(1, h_max + 1):
        if m % 3 == 0: continue
        g = 1 if m % 3 == 1 else 2
        while g < GMAX:
            a = ((1 << g)*m + 1)//3
            (inr if a <= h_max else outr)[m].append((a, g))
            g += 2
    Sj = [[0]*(h_max + 1) for _ in range(r_depth + 1)]
    Sinf = [0]*(h_max + 1)
    pw = [3**j for j in range(r_depth + 1)]
    for m in range(1, h_max + 1):
        if not outr[m]: continue
        acc = [0]*(r_depth + 1); accinf = 0
        for (a, g) in outr[m]:
            for j in range(r_depth + 1):
                acc[j] += -((-2*Q[j][a % pw[j]]) // (1 << (g-1)))
            mn = min(Q[j][a % pw[j]] for j in range(1, r_depth + 1))
            accinf += -((-3*mn) // (1 << (g-1)))            # (3/2) * min
        for j in range(r_depth + 1): Sj[j][m] = acc[j]
        Sinf[m] = accinf
    return inr, Sj, Sinf

def main_tail(m):
    """doubled tail for g >= 50: children bounded by 3D/2, i.e. 2^(2-g) * D"""
    if m % 3 == 0: return 0
    gT = 50 if m % 3 == 2 else 51
    return 1 << (63 - gT)

def dynamics(h_max, steps, Q):
    """returns (max over k of q_k(1), q_steps(1)); values are doubled"""
    inr, Sj, Sinf = build_plan(h_max, R, Q)
    tails = [main_tail(m) for m in range(h_max + 1)]
    q = [0]*(h_max + 1)
    for m in range(1, h_max + 1): q[m] = 2*D
    best = 0
    for k in range(1, steps + 1):
        nq = [0]*(h_max + 1)
        j = k - 1
        for m in range(1, h_max + 1):
            if m % 3 == 0: continue
            s = tails[m]
            for (a, g) in inr[m]:
                s += -((-q[a]) // (1 << (g-1)))
            s += Sj[j][m] if j <= R else Sinf[m]
            nq[m] = s
        q = nq
        if q[1] > best: best = q[1]
    return best, q[1]

def tail_sum(m=51, r=F(2, 3)):
    """exact rational sum_{n>=m} (16 n(n+1)+1) r^n"""
    one = 1 - r
    s0 = r**m/one
    s1 = r**m*(m/one + r/one**2)
    s2 = r**m*(m*m/one + 2*m*r/one**2 + r*(1 + r)/one**3)
    return 16*s2 + 16*s1 + s0

def tail_sum_check(m=51, r=F(2, 3)):
    partial = sum((16*n*(n+1) + 1)*r**n for n in range(m, m + 400))
    return abs(partial - tail_sum(m, r)) < F(1, 10**12)

if __name__ == '__main__':
    Q = residue_table(R)
    best, q50 = dynamics(H, K, Q)
    ratio = F(q50, 2*D)                 # q_50(1)/D
    S = tail_sum(51)                   # sum_{n>=51} (16 n(n+1)+1) (2/3)^n
    total = ratio + S
    bound4 = F(-((-total.numerator*10000)//total.denominator), 10000)

    assert F(best, 2*D) < TARGET, ('max q_k(1)/D >= 1.4672', F(best, 2*D))
    assert best == q50, ('maximum not attained at k = 50', best, q50)
    assert total < TARGET, ('q_50(1)/D + tail >= 1.4672', total)
    assert bound4 >= total, ('rounded bound below the certified value', bound4)
    assert tail_sum_check(), 'closed form for the tail sum is inconsistent'
    for i in range(1, R + 1):
        assert F(max(Q[i]), D) < TARGET, ('residue table level too large', i)

    print('H = %d, D = 2^60, K = %d, residue depth r = %d' % (H, K, R))
    print('max_{1<=k<=50} q_k(1)/D = %s = %s   (< 917/625)'
          % (F(best, 2*D), float(F(best, 2*D))))
    print('q_50(1)/D = %s = %s' % (ratio, float(ratio)))
    print('sum_{n>=51} (16 n(n+1)+1) (2/3)^n = %s = %s' % (S, float(S)))
    print('q_50(1)/D + tail = %s = %s   (< 917/625)' % (total, float(total)))
    print('rational bound, four decimals, rounded up: %s = %s' % (bound4, float(bound4)))
    print('all assertions hold')

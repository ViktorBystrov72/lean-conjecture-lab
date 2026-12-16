#!/usr/bin/env python3
"""Certified rational bounds for the selected BAB rows with weighted sources.

The file is self-contained (standard library only), performs no search, writes
no files and prints no floating point numbers: every reported number is an
exact rational interval, shown as an exact decimal truncation.

Model
-----
A block of length l comes with a list of deadline positions; the remaining
positions are free.  For an initial excess b (0 <= b <= l) and a word x the
excess d starts at d = b and is updated, position by position, by

    d  <-  d + x_t - [t is a deadline],      a word is forbidden as soon as d < 0,

a one is "early" (and pays h_t) when x_t = 1 and (t is free or d > 0), and the
weight of an admissible word is

    w(x) = r^(d_final - b) * prod h_t over the early ones.

B(x) = sum_{t: x_t = 1} 2^t 3^(-ones before t)  (mod 2^l), always evaluated as
an integer, and

    E_l(b) = sum_s ( sum_{x,y: B(x)+B(y) = s mod 2^l} w(x) w(y) )^2 ,
    L_l    = (1/4) ln max_b E_l(b).

The two blocks used here are the long BAB block of 8 bits, free at 0,3,5 and
with deadlines 1,2,4,6,7, and the short block of 3 bits, free at 0 with
deadlines 1,2.

Rows
----
occupation  h_t = z constant,  B = (2*theta-1) L_8 + (3-5*theta) L_3,
            B* = max(B, G + ln z),  p = (H_a - B*)/ln(1/z);
reciprocal  h_t = exp(-t' cost_t); the phase integral is no longer split but
            quadratured on the endpoints of the phase interval:  L_8 on
            [u,v] = [3/8, 27/64] with cost8(C), L_3 on [27/64, 4/9] with
            cost3(C) = (C, 2C/3, 7/16);  a8 = 2*theta-1, a3 = 3-5*theta,
            w8 = 1/ln2 - a8*u/(v-u), w3 = 1/ln2 - a3*u/(v-u) and
            B = w8 L_8(v) + (a8-w8) L_8(u) + w3 L_3(v) + (a3-w3) L_3(u),
            B* = max(B, G - t'/(4 ln2)),
            W = (H_a - B*)/t', X = 1 - 2 ln2 W, Y = (1/(2 ln2) - W)/3.

theta = ln3/ln2 - 1, gamma = 1+theta, G = gamma ln gamma - theta ln theta,
H_a = 3 ln3/(4a).
"""
import math
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("assertions are disabled: run this file without -O")

GRID = F(10)**10                      # grid for outward rounding

# --------------------------------------------------------------- intervals
def _chk(iv):
    assert iv[0] <= iv[1], ('interval inverted', iv)
    return iv

def iadd(a, b): return _chk((a[0]+b[0], a[1]+b[1]))
def isub(a, b): return _chk((a[0]-b[1], a[1]-b[0]))
def imul(a, b):
    p = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
    return _chk((min(p), max(p)))
def idiv(a, b):
    assert b[0] > 0, ('non-positive denominator', b)
    q = (a[0]/b[0], a[0]/b[1], a[1]/b[0], a[1]/b[1])
    return _chk((min(q), max(q)))

# --------------------------------------------------------------- rational ln
def _atanh_bounds(t, N=30):
    """2*atanh(t) = 2 sum t^(2k+1)/(2k+1); the positive tail is bounded
    geometrically by 2 t^(2N+1)/((2N+1)(1-t^2))"""
    s = F(0); p = t
    for k in range(N):
        s += p/(2*k+1); p *= t*t
    s *= 2
    tail = 2*abs(p)/((2*N+1)*(1 - t*t))
    return (s - tail, s + tail)

LN2 = _atanh_bounds(F(1, 3))

def ln_bounds(q):
    """rigorous interval for ln(q), q > 0 rational"""
    q = F(q); assert q > 0
    k = 0; y = q
    while y >= 2: y /= 2; k += 1
    while y <  1: y *= 2; k -= 1
    lo, hi = _atanh_bounds((y - 1)/(y + 1))
    if k >= 0: a, b = k*LN2[0], k*LN2[1]
    else:     a, b = k*LN2[1], k*LN2[0]
    return _chk((lo + a, hi + b))

def iln(a):
    assert a[0] > 0, ('ln of non-positive interval', a)
    return _chk((ln_bounds(a[0])[0], ln_bounds(a[1])[1]))

# --------------------------------------------------------------- rational e^-x
def floor_grid(q):
    q = F(q)*GRID; return F(q.numerator//q.denominator, GRID)
def ceil_grid(q):
    q = F(q)*GRID; return F(-((-q.numerator)//q.denominator), GRID)

def exp_neg_bounds(x):
    """rigorous interval for e^{-x}, x >= 0 rational.
    upper: e^x >= sum_{j<=25} x^j/j!  =>  e^{-x} <= 1/sum  (rounded up);
    lower: alternating series with 41 terms, |remainder| <= x^41/41!"""
    x = F(x); assert x >= 0
    s = F(1); term = F(1)
    for j in range(1, 26):
        term *= x/j; s += term
    hi = ceil_grid(F(1)/s)
    a = F(1); term = F(1)
    for j in range(1, 41):
        term *= -x/j; a += term
    err = x**41/F(math.factorial(41))
    lo = floor_grid(a - err)
    return _chk((lo, hi))

# --------------------------------------------------------------- the blocks
DEAD3 = (0, 1, 1)                      # free at 0, deadlines 1,2
DEAD8 = (0, 1, 1, 0, 1, 0, 1, 1)      # free at 0,3,5, deadlines 1,2,4,6,7

def block_words(l, dead):
    """for every word: modular B(x) and, for every b, the early positions,
    the final excess and whether the word is admissible"""
    free = [t for t in range(l) if not dead[t]]
    out = []
    for mask in range(1 << l):
        bits = [(mask >> t) & 1 for t in range(l)]
        ones = 0; B = 0
        for t in range(l):
            if bits[t]:
                B += (1 << t)*pow(3, -ones, 1 << l); ones += 1
        B %= (1 << l)
        per_b = []
        for b in range(l + 1):
            d = b; early = []; ok = True
            for t in range(l):
                if bits[t] and (t in free or d > 0):
                    early.append(t)
                d = d + bits[t] - dead[t]
                if d < 0:
                    ok = False; break
            per_b.append((ok, tuple(early), (d - b) if ok else 0))
        out.append((B, per_b))
    return out

def energy_int(A, n):
    """exact integer sum_s (A *_cyc A)[s]^2 through the cyclic autocorrelation"""
    half = n >> 1
    R = sum(A[u]*A[u] for u in range(n)); E = R*R
    for dd in range(1, half):
        R = sum(A[u]*A[(u + dd) % n] for u in range(n)); E += 2*R*R
    if n % 2 == 0:
        R = sum(A[u]*A[(u + half) % n] for u in range(n)); E += R*R
    return E

def block_L(l, dead, r, h):
    """h: list of (lo,hi) rationals, one per position.
    returns (L_lo, L_hi, argmax_b, maxE_lo, maxE_hi) with E = S/D^4 exact"""
    words = block_words(l, dead)
    for t in range(l):
        assert 0 <= h[t][0] <= h[t][1], ('non-positive weight bound', t)
    D = 1
    for b in range(l + 1):
        for (B, per_b) in words:
            ok, early, e = per_b[b]
            if not ok: continue
            wl = r**e; wh = wl
            for t in early:
                wl *= h[t][0]; wh *= h[t][1]
            for w in (wl, wh):
                D = D*w.denominator//math.gcd(D, w.denominator)
    D4 = D**4
    slo = None; shi = None; argb = None
    for b in range(l + 1):
        Alo = [0]*(1 << l); Ahi = [0]*(1 << l)
        for (B, per_b) in words:
            ok, early, e = per_b[b]
            if not ok: continue
            wl = r**e; wh = wl
            for t in early:
                wl *= h[t][0]; wh *= h[t][1]
            assert (wl*D).denominator == 1 and (wh*D).denominator == 1
            Alo[B] += int(wl*D); Ahi[B] += int(wh*D)
        Sb_lo = energy_int(Alo, 1 << l); Sb_hi = energy_int(Ahi, 1 << l)
        if slo is None or Sb_lo > slo: slo = Sb_lo
        if shi is None or Sb_hi > shi: shi = Sb_hi; argb = b
    Elo = floor_grid(F(slo, D4)); Ehi = ceil_grid(F(shi, D4))
    lo = ln_bounds(Elo)[0]; hi = ln_bounds(Ehi)[1]
    return (lo/4, hi/4, argb, Elo, Ehi)

# --------------------------------------------------------------- constants
THETA = isub(idiv(ln_bounds(3), LN2), (F(1), F(1)))
GAMMA = iadd((F(1), F(1)), THETA)
G = isub(imul(GAMMA, iln(GAMMA)), imul(THETA, iln(THETA)))
A8 = isub(imul((F(2), F(2)), THETA), (F(1), F(1)))       # 2*theta-1
A3 = isub((F(3), F(3)), imul((F(5), F(5)), THETA))     # 3-5*theta
TWO_LN2 = imul((F(2), F(2)), LN2)

def H_of(a):
    return idiv(imul((F(3), F(3)), ln_bounds(3)), (4*a, 4*a))

def cost8(C):
    C = F(C)
    return (C, 2*C/3, F(7,16), 8*C/9, F(7,16),
            min(F(32,27)*C, F(15,32)), 64*C/81, F(7,16))

def cost3(C):
    C = F(C)
    return (C, 2*C/3, F(7,16))

U8, V8 = F(3, 8), F(27, 64)
U3, V3 = F(27, 64), F(4, 9)
W8 = isub(idiv((F(1), F(1)), LN2),
          idiv(imul(A8, (U8, U8)), (V8 - U8, V8 - U8)))
LEFT8 = isub(A8, W8)
W3 = isub(idiv((F(1), F(1)), LN2),
          idiv(imul(A3, (U3, U3)), (V3 - U3, V3 - U3)))
LEFT3 = isub(A3, W3)

# --------------------------------------------------------------- printing
def dec(q, nd=12, up=False):
    """exact decimal expansion of a rational (integer arithmetic only);
    with up=True the value is rounded up, otherwise it is rounded down"""
    q = F(q)
    n = q.numerator*10**nd; d = q.denominator
    v = -((-n)//d) if up else n//d
    neg = v < 0
    if neg: v = -v
    s = str(v).rjust(nd + 1, '0')
    return ('-' if neg else '') + s[:-nd] + '.' + s[-nd:]

def show(name, iv, nd=12):
    """lower endpoint rounded down, upper endpoint rounded up"""
    print('    %-24s [%s , %s]'
          % (name, dec(iv[0], nd), dec(iv[1], nd, up=True)))

# --------------------------------------------------------------- occupation
OCC = [(F(5116201, 10**6), F(13, 50),    F(23, 20)),
       (F(3),             F(19, 50),    F(27, 20)),
       (F(2),             F(387, 1000), F(27, 20))]
OCC_P = {F(5116201, 10**6): (F(88324, 10**6),  F(88326, 10**6)),
         F(3):             (F(189111, 10**6), F(189114, 10**6)),
         F(2):             (F(1, 3),          F(333703, 10**6))}

def occupation_rows():
    rows = []
    for (a, z, r) in OCC:
        L8 = block_L(8, DEAD8, r, [(z, z)]*8)
        L3 = block_L(3, DEAD3, r, [(z, z)]*3)
        B = iadd(imul(A8, (L8[0], L8[1])), imul(A3, (L3[0], L3[1])))
        thr = iadd(G, ln_bounds(z))
        Bstar = (max(B[0], thr[0]), max(B[1], thr[1]))
        p = idiv(isub(H_of(a), Bstar), ln_bounds(1/z))
        lo, hi = OCC_P[a]
        assert B[0] > thr[1], ('admissibility G+ln z <= B fails', a)
        assert lo < p[0] and p[1] < hi, ('p outside the expected window', a)
        rows.append((a, z, r, L8, L3, B, thr, Bstar, p))
    return rows

# --------------------------------------------------------------- reciprocal
REC = [(F(5116201, 10**6), F(7, 2),  F(6, 5)),
       (F(3),             F(27, 10), F(27, 20)),
       (F(2),             F(27, 10), F(27, 20))]
REC_W = {F(5116201, 10**6): (F(34775, 10**6),  F(34778, 10**6)),
         F(3):             (F(73570, 10**6),  F(73573, 10**6)),
         F(2):             (F(124432, 10**6), F(124435, 10**6))}
REC_X = {F(5116201, 10**6): (F(951787, 10**6), F(951790, 10**6)),
         F(3):             (F(898007, 10**6), F(898010, 10**6)),
         F(2):             (F(827498, 10**6), F(827501, 10**6))}
REC_Y = {F(5116201, 10**6): (F(228855, 10**6), F(228858, 10**6)),
         F(3):             (F(215924, 10**6), F(215927, 10**6)),
         F(2):             (F(198970, 10**6), F(198973, 10**6))}

def reciprocal_rows():
    rows = []
    for (a, tp, r) in REC:
        h8u = [exp_neg_bounds(tp*c) for c in cost8(U8)]
        h8v = [exp_neg_bounds(tp*c) for c in cost8(V8)]
        h3u = [exp_neg_bounds(tp*c) for c in cost3(U3)]
        h3v = [exp_neg_bounds(tp*c) for c in cost3(V3)]
        L8u = block_L(8, DEAD8, r, h8u); L8v = block_L(8, DEAD8, r, h8v)
        L3u = block_L(3, DEAD3, r, h3u); L3v = block_L(3, DEAD3, r, h3v)
        B = iadd(iadd(imul(W8,   (L8v[0], L8v[1])),
                       imul(LEFT8, (L8u[0], L8u[1]))),
                 iadd(imul(W3,   (L3v[0], L3v[1])),
                       imul(LEFT3, (L3u[0], L3u[1]))))
        thr = isub(G, idiv((tp, tp), imul((F(4), F(4)), LN2)))
        Bstar = (max(B[0], thr[0]), max(B[1], thr[1]))
        W = idiv(isub(H_of(a), Bstar), (tp, tp))
        X = isub((F(1), F(1)), imul(TWO_LN2, W))
        Y = idiv(isub(idiv((F(1), F(1)), TWO_LN2), W), (F(3), F(3)))
        wl, wh = REC_W[a]; xl, xh = REC_X[a]; yl, yh = REC_Y[a]
        assert B[0] > thr[1], ('admissibility G - t/(4ln2) <= B fails', a)
        assert wl < W[0] and W[1] < wh, ('W outside the expected window', a)
        assert xl < X[0] and X[1] < xh, ('X outside the expected window', a)
        assert yl < Y[0] and Y[1] < yh, ('Y outside the expected window', a)
        rows.append((a, tp, r, L8u, L8v, L3u, L3v, B, thr, Bstar, W, X, Y))
    return rows

def main():
    print('occupation: h_t = z, B = (2t-1)L8 + (3-5t)L3, B* = max(B, G+ln z),')
    print('            p = (H_a - B*)/ln(1/z)')
    for (a, z, r, L8, L3, B, thr, Bstar, p) in occupation_rows():
        print('  a = %s, z = %s, r = %s' % (a, z, r))
        show('L_8', (L8[0], L8[1])); show('max E_8 (b = %d)' % L8[2], (L8[3], L8[4]))
        show('L_3', (L3[0], L3[1])); show('max E_3 (b = %d)' % L3[2], (L3[3], L3[4]))
        show('B', B); show('threshold G+ln z', thr); show('B*', Bstar)
        show('p', p)
    print('')
    print('reciprocal: h_t = exp(-t cost_t), endpoint quadrature of the phase integral')
    for (a, tp, r, L8u, L8v, L3u, L3v, B, thr, Bstar, W, X, Y) in reciprocal_rows():
        print('  a = %s, t = %s, r = %s' % (a, tp, r))
        show('L_8(u = 3/8)', (L8u[0], L8u[1]))
        show('L_8(v = 27/64)', (L8v[0], L8v[1]))
        show('L_3(u = 27/64)', (L3u[0], L3u[1]))
        show('L_3(v = 4/9)', (L3v[0], L3v[1]))
        show('B', B); show('threshold G - t/(4ln2)', thr); show('B*', Bstar)
        show('W', W); show('X', X); show('Y', Y)
    print('')
    print('all certified bounds hold')

if __name__ == '__main__':
    main()

"""Pitch cover for the excess lengths in LONG_SECTIONS.md."""

from fractions import Fraction
from math import isqrt

Q = 10**8
MESH = 1000
PITCH = 2000
START = 2050
END = 3000


def ceil_ratio(a, b):
    return -(-a // b)


def root(a):
    k = isqrt(a)
    assert k*k <= a < (k+1)**2
    return k


def span_gap(s):
    # Upper bound for Q times (S(s/Q) - s/Q), for 2 < s/Q < 3.
    t = root(Q**2 + (8*Q**3)//(s-2*Q))+1
    assert t*t*(s-2*Q) > Q**2*(s+6*Q)
    return ceil_ratio(s*(t-3*Q), 4*Q)


def pitch_cover():
    assert Q % MESH == 0 and Q % PITCH == 0
    assert 2*MESH < START < END == 3*MESH
    R = root(8*Q**2)+1
    levels = [(i*(Q//MESH), span_gap(i*(Q//MESH)))
              for i in range(END-1, START-1, -1)]
    maxima = [(0, 0) for _ in levels]
    for i in range(PITCH//2):
        a, b = i*(Q//PITCH), (i+1)*(Q//PITCH)
        lo, hi = root(Q**2-b*b), root(Q**2-a*a)+1
        total = 0
        for j, (s, gap) in enumerate(levels):
            k = R-lo*s//Q
            rest = Q**2-a*s
            if k <= 0 or rest <= 0:
                assert total == 0
                continue
            h = ceil_ratio(b*k*Q + hi*rest, Q**2)
            g = ceil_ratio(hi*gap, Q)
            if a:
                g = min(g, ceil_ratio(hi*rest, a*Q))
            assert h*Q >= a*max(k, g) and min(k, g) >= 0
            total += 2*Q*h*(k+g) - a*(k*k+g*g)
            maxima[j] = max(maxima[j], (total, i))
    return {END-1-i: (value, index)
            for i, (value, index) in enumerate(maxima)}


def clip(vertices, f):
    """Keep f >= 0 on a convex polygon with rational coordinates."""
    out = []
    for a, b in zip(vertices, vertices[1:] + vertices[:1]):
        x, y = f(*a), f(*b)
        if x >= 0:
            out.append(a)
        if x*y < 0:
            out.append(tuple(u + x*(v-u)/(x-y) for u, v in zip(a, b)))
    return out


def project(a, p, t, s, S):
    # Project the conditions for [r, r+m] onto (j,b). Its length
    # m includes a possible central gap. Eliminate r by comparing
    # every lower bound with every upper bound, including p=0.
    area = 0
    z = Fraction(12)
    for side in (-1, 1):
        box = [(-z, -z), (z, -z), (z, z), (-z, z)]
        box = clip(box, lambda j, b: side*(j-a))

        def m(j):
            return t*s + (2*(j-a) if side == 1 else 0)

        box = clip(box, lambda j, b: t*S - m(j))
        box = clip(box, lambda j, b: 2*(j+a) - m(j))
        box = clip(box, lambda j, b: t - p*m(j))
        box = clip(box, lambda j, b: b + t/2 + p*(j+a-m(j)))
        box = clip(box, lambda j, b: t/2 - b + p*(j+a-m(j)))
        assert all(abs(j) < z and abs(b) < z for j, b in box)
        area += sum((x*v-y*u for (x, y), (u, v) in
                     zip(box, box[1:] + box[:1])), Fraction(0))/2
    return area


def cross_check():
    n = 0
    for v in range(1, 9):
        z = Fraction(v, 16)
        S = (3+z*z)/(1-z*z)
        s = S*(1-z)
        assert 2*(s-2)*S*S - s*(s-2)*S - s*s == 0
        assert (4*S/s-1)**2 == 1+8/(s-2)
        for i in range(18):
            y = Fraction(i, 64)
            p, t = 2*y/(1+y*y), (1-y*y)/(1+y*y)
            for a in (Fraction(7, 10), Fraction(5, 7), Fraction(3, 4)):
                assert 2*a < t*s
                k, g = 4*a-t*s, t*(S-s)
                if p:
                    g = min(g, t*(1/p-s))
                if k == 0 or g == 0:
                    # Equality of chord capacity or slab capacity with
                    # the target does not give a strict superlevel.
                    continue
                H = t + p*(4*a-2*t*s)
                val = (2*H*(k+g)-p*(k*k+g*g))/4 if min(k, g) > 0 else 0
                assert project(a, p, t, s, S) == val
                n += 1
    print("Rational polygon comparisons", n)


# Cutoffs in thousandths and upper bounds in millionths.
LIMITS = {
    2100: 497230, 2200: 342840, 2300: 235840, 2400: 156140,
    2450: 123970, 2500: 96140, 2550: 72250, 2575: 61700,
    2600: 52000, 2625: 43160, 2650: 35140, 2700: 21490,
    2750: 10880, 2800: 3860, 2830: 2223, 2840: 1821,
    2850: 1480, 2860: 1182, 2880: 725, 2900: 410,
    2925: 170, 2950: 50, 2975: 7,
}


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    maxima = pitch_cover()
    for i, bound in LIMITS.items():
        total, j = maxima[i]
        assert 10**6*total <= bound*4*Q**3*MESH
        print(f"cutoff {i}/1000   excess <= {bound}/1000000   worst cell {j}")
    cross_check()


if __name__ == "__main__":
    main()

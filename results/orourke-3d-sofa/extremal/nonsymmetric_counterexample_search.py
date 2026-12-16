#!/usr/bin/env python3
"""Search for a rational nonsymmetric bridge pose whose tube meets k4LowerWall.

The pose parameters are rational when

    k  = (1 - t^2)/(1 + t^2),   s  = 2t/(1 + t^2),          (unit circle)
    d1 = s*(1 - u^2)/(1 + u^2), d2 = s*2u/(1 + u^2),          (azimuth)

with rational t, u in (0,1). The only irrational quantity left is the material
square diagonal factor 1/sqrt2, which enters the marker coordinates and the
gauge. The gauge at a wall point (0, y, z) is

    G = (sqrt2/s) * ( |d2*X - d1*(z-Z)| + |k*d1*X + s^2*(1-y) + k*d2*(z-Z)| ),

with X = -x0 = d1*(D-1) + d2/(sqrt2*s) - 1 and D = 4/k.

The script reports rational poses for which

  * all three marked support points are in their corridor regions, and
  * some point of k4LowerWall = {x=0} x [0,1] x [0,1] has gauge <= 1,

i.e. the local hinge estimate used for the symmetric family cannot be applied.

Usage: python3 nonsymmetric_counterexample_search.py
"""
import math
from fractions import Fraction as F

SQ2 = math.sqrt(2.0)


def pose(t, u):
    k = (1 - t * t) / (1 + t * t)
    s = 2 * t / (1 + t * t)
    d1 = s * (1 - u * u) / (1 + u * u)
    d2 = s * 2 * u / (1 + u * u)
    return k, s, d1, d2, 4.0 / k


def x0_of(d1, d2, D, s):
    return 1.0 - d1 * (D - 1.0) - d2 / (SQ2 * s)


def gauge_wall(k, s, d1, d2, X, Z, y, z):
    w = z - Z
    u = 1.0 - y
    return (SQ2 / s) * (abs(d2 * X - d1 * w)
                        + abs(k * d1 * X + s * s * u + k * d2 * w))


def feasible_z(d1, d2, D, s):
    a = d1 / (SQ2 * s)
    c = d2 * D + a
    b = d2 * (D - 1.0) - a
    return max(-a, -b, 1.0 - c), min(1.0 - a, 1.0 - b)


def marker_ok(d1, d2, D, s, Z, tol=1e-12):
    a = d1 / (SQ2 * s)
    x_low = x0_of(d1, d2, D, s) - d2 / (SQ2 * s)
    z_low = Z + a
    x_up = 1.0 + d1 - SQ2 * d2 / s
    z_up = Z + d2 * D + a
    z_mid = Z + d2 * (D - 1.0) - a
    return (x_low < 0.0
            and -tol <= z_low <= 1.0 + tol
            and -tol <= x_up <= 1.0 + tol
            and z_up > 1.0
            and -tol <= z_mid <= 1.0 + tol)


def rationals(limit):
    out = []
    for den in range(2, limit + 1):
        for num in range(1, den):
            if math.gcd(num, den) == 1:
                out.append(F(num, den))
    return sorted(set(out))


def main():
    best = []
    for t in rationals(12):
        for u in rationals(16):
            k, s, d1, d2, D = pose(float(t), float(u))
            if not (7 / 9 <= k < 0.90102578):
                continue
            X = -x0_of(d1, d2, D, s)
            if X <= 0:
                continue
            lo, hi = feasible_z(d1, d2, D, s)
            if lo > hi:
                continue
            for j in range(0, 21):
                Z = lo + (hi - lo) * j / 20
                if not marker_ok(d1, d2, D, s, Z):
                    continue
                for (y, z) in ((1.0, 0.0), (1.0, 1.0), (0.0, 0.0), (0.0, 1.0)):
                    value = gauge_wall(k, s, d1, d2, X, Z, y, z)
                    if value <= 1.0:
                        best.append((value, t, u, k, s, d1, d2, D, Z, y, z))
    best.sort()
    if not best:
        print("no rational candidate found in the scanned grid")
        return
    print(f"{len(best)} candidates; the ten with the smallest gauge:")
    for row in best[:10]:
        value, t, u, k, s, d1, d2, D, Z, y, z = row
        print(f"  gauge={value:.6f} t={t} u={u} k={k:.6f} s={s:.6f} "
              f"d1={d1:.6f} d2={d2:.6f} D={D:.6f} Z={Z:.6f} "
              f"wall point (0,{y:.0f},{z:.0f})")
    print()
    print("== exact rational forms of the leading candidates ==")
    for row in best[:5]:
        value, t, u, k, s, d1, d2, D, Z, y, z = row
        tf, uf = t, u
        kf = (1 - tf * tf) / (1 + tf * tf)
        sf = 2 * tf / (1 + tf * tf)
        d1f = sf * (1 - uf * uf) / (1 + uf * uf)
        d2f = sf * 2 * uf / (1 + uf * uf)
        Df = 4 / kf
        print(f"  t={tf} u={uf}: k={kf} s={sf} d1={d1f} d2={d2f} D={Df}")


if __name__ == "__main__":
    main()

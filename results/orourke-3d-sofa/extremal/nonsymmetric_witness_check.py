#!/usr/bin/env python3
"""Exact verification of a rational nonsymmetric bridge witness in Q(sqrt2).

The nonsymmetric bridge family of the extremal directory has material axis

    e = (d1, k, d2),   k^2 + d1^2 + d2^2 = 1,   s = sqrt(d1^2 + d2^2),

material diagonal directions

    w_h = (d2, 0, -d1)/s,   w_g = (-k*d1, s, -k*d2)/s = e x w_h,

and base point (x0, 1, z0) with

    x0 = 1 - d1*(D-1) - d2/(sqrt2*s),   D = 4/k.

The three marked support points are the material corners

    lower  (station 0,   h = -1/sqrt2, g = 0),
    upper  (station D,   h = -1/sqrt2, g = 0),
    middle (station D-1, h = +1/sqrt2, g = 0),

so the middle one lies on the outer core wall x = 1 by construction. The
transported entrance square tube is {|h| + |g| <= 1/sqrt2}, whose world gauge is

    G(p) = |(sqrt2/s)*(d2*(x-x0) - d1*(z-z0))|
         + |(sqrt2/s)*(-k*d1*(x-x0) + s^2*(y-1) - k*d2*(z-z0))|.

Every quantity below lies in Q(sqrt2). Signs are decided with the rigorous
bounds 1414/1000 < sqrt2 < 1415/1000, so the script is an exact certificate and
not a floating point check.

Usage: python3 nonsymmetric_witness_check.py
"""
from fractions import Fraction as F

L = F(1414, 1000)
U = F(1415, 1000)


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def mul(a, b):
    return (a[0] * b[0] + 2 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def scale(c, a):
    return (c * a[0], c * a[1])


def to_q(c):
    return (F(c), F(0))


def sign_of(a):
    """Rigorous sign of p + q*sqrt2 using L < sqrt2 < U."""
    p, q = a
    if q >= 0:
        lo = p + q * L
        hi = p + q * U
    else:
        lo = p + q * U
        hi = p + q * L
    if lo > 0:
        return 1
    if hi < 0:
        return -1
    if p == 0 and q == 0:
        return 0
    return None


def bounds(a):
    p, q = a
    if q >= 0:
        return p + q * L, p + q * U
    return p + q * U, p + q * L


def show(name, a):
    lo, hi = bounds(a)
    return f"{name} = {a[0]} + ({a[1]})*sqrt2 ~ [{float(lo):.6f},{float(hi):.6f}]"


def check(k, s, d1, d2, D, z0, label):
    k, s, d1, d2, D, z0 = (F(v) for v in (k, s, d1, d2, D, z0))
    half_sqrt2 = (F(0), F(1, 2))
    sqrt2 = (F(0), F(1))
    print(f"=== {label} ===")
    print(f"k={k} s={s} d1={d1} d2={d2} D={D} z0={z0}")
    print(f"k^2+d1^2+d2^2 = {k*k + d1*d1 + d2*d2},  k*D = {k*D},  "
          f"s^2 = {s*s},  d1^2+d2^2 = {d1*d1 + d2*d2}")
    x0 = sub(to_q(1 - d1 * (D - 1)), scale(d2 / s, half_sqrt2))
    print(show("x0", x0))

    def marker(station, hsign):
        x = add(x0, add(to_q(d1 * station), scale(d2 / s, scale(hsign, half_sqrt2))))
        y = to_q(1 + k * station)
        z = add(to_q(z0 + d2 * station), scale(-d1 / s, scale(hsign, half_sqrt2)))
        return x, y, z

    low = marker(F(0), F(-1))
    up = marker(D, F(-1))
    mid = marker(D - 1, F(1))
    for name, p in (("lower", low), ("upper", up), ("middle", mid)):
        print(show(f"  {name}.x", p[0]))
        print(show(f"  {name}.y", p[1]))
        print(show(f"  {name}.z", p[2]))

    conds = [
        ("lower.x < 0", low[0], -1),
        ("lower.z >= 0", low[2], 1),
        ("lower.z <= 1", sub(to_q(1), low[2]), 1),
        ("upper.x >= 0", up[0], 1),
        ("upper.x <= 1", sub(to_q(1), up[0]), 1),
        ("upper.z > 1", sub(up[2], to_q(1)), 1),
        ("middle.x = 1", sub(mid[0], to_q(1)), 0),
        ("middle.y >= 0", mid[1], 1),
        ("middle.y <= 6", sub(to_q(6), mid[1]), 1),
        ("middle.z >= 0", mid[2], 1),
        ("middle.z <= 1", sub(to_q(1), mid[2]), 1),
    ]
    ok = True
    for name, value, wanted in conds:
        sgn = sign_of(value)
        good = (sgn == wanted)
        ok = ok and good
        print(f"  {'OK  ' if good else 'FAIL'} {name}: sign {sgn} (wanted {wanted})")

    sqrt2_over_s = (F(0), F(1) / s)
    L1 = mul(sqrt2_over_s, sub(scale(d2, sub(to_q(0), x0)),
                               scale(d1, sub(to_q(0), to_q(z0)))))
    L2 = mul(sqrt2_over_s, add(scale(k * d1, x0), scale(k * d2, to_q(z0))))
    g1, g2 = sign_of(L1), sign_of(L2)
    print(show("  L1", L1))
    print(show("  L2", L2))
    print(f"  signs: L1 {g1}, L2 {g2}")
    if g1 is not None and g2 is not None:
        G = add(scale(F(g1), L1), scale(F(g2), L2))
        lo, hi = bounds(G)
        print(f"  gauge at (0,1,0): [{float(lo):.6f},{float(hi):.6f}]  <= 1: {hi <= 1}")
        ok = ok and hi <= 1
    else:
        print("  gauge sign not decided")
        ok = False
    print(f"  VERDICT: {'all local conditions hold' if ok else 'some condition fails'}")
    print()
    return ok


def main():
    check(F(80, 89), F(39, 89), F(117, 445), F(156, 445), F(89, 20), F(1, 12),
          "A: k=80/89, d1=117/445, d2=156/445, z0=1/12")
    check(F(15, 17), F(8, 17), F(760, 3281), F(1344, 3281), F(68, 15), F(-1, 10),
          "B: k=15/17, d1=760/3281, d2=1344/3281, z0=-1/10")


if __name__ == "__main__":
    main()

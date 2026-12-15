"""Integer and Arb enclosures for the first three boundary transforms.
The grid and constants follow the enclosure in Spectrum.tex.
"""

from itertools import accumulate
from math import isqrt

from flint import acb, arb, ctx

ctx.prec = 160
Q = 1 << 384
r = isqrt(2 * Q * Q)
nu = arb(84) / 25
xi = arb(2).sqrt() - 1
d = 2048
L = 32
N = L * d


def roots():
    def angle(x):
        return (x / (2 * xi.sqrt() * (x / 2).sinh())).acos()

    def test(x):
        f = angle(x)
        return xi.sqrt() * (x / 2).cosh() * f.sin() - f

    for m, c in enumerate(
        ("3.39336116350949", "5.46146257315521", "6.45243370983681", "7.10703767542514")
    ):
        v = arb(c)
        rad = arb("1e-13")
        u = arb(c + " +/- 1e-13")
        if not m:

            def char(t):
                return 2 * xi.sqrt() * (t / 2).sinh() - t

            assert char(v - rad) < 0 < char(v + rad)
            yield acb(u)
        else:
            assert test(v - rad) < arb.pi() * m < test(v + rad)
            yield acb(u, 2 * (arb.pi() * m + angle(u)))


def bounds():
    def B(x):
        return 2 * (x / 2).sinh() / x

    a = xi * B(nu) ** 2
    b = a * B(2 * nu) / (3 + xi)
    assert b > 1 and 2 * b.sqrt() - b - a > arb("0.003") and b + 1 + xi < 3
    assert (-nu * L).exp() * 2**154 < 1
    assert xi / (1 + xi) < arb(3) / 10
    print("supersolution a, b, margin:", a, b, 2 * b.sqrt() - b - a)


def sliding(X, up):
    v = list(accumulate(X, initial=0))
    if up:
        return [(b - a + d - 1) // d for a, b in zip(v, v[d:])]
    return [(b - a) // d for a, b in zip(v, v[d:])]


def iterate(up, steps):
    # Cellwise bounds for l on [0,L). Use a constant tail majorant.
    a = r + up
    left = [Q] * d
    right = [(Q >> 154) if up else 0] * d
    v = [((3 * Q + 9) // 10) if up else 0] * N
    for i in range(steps):
        u = sliding(left + v + right, up)
        q = u[:-2] if up else u[2:]
        g = [((a - x) * x * Q) // ((2 * Q + a) * (Q - x) + x * x) + up for x in q]
        z = sliding(g, up)
        v = [(s * Q) // (Q + s) + up for s in z]
        if i % 64 == 63:
            print("iteration", i + 1, "upper", up, flush=True)
    assert len(v) == N and max(v) < Q
    return v, sliding(left + v + right, up)


def source():
    lo, u = iterate(0, 192)
    hi, v = iterate(1, 192)
    assert min(lo) >= 0 and max(hi) < Q and all(x <= y for x, y in zip(lo, hi))
    # B[l] at positions i/d-1/2. For l over a cell, the moving
    # integral samples subintervals between grid positions i and i+2.
    assert min(u) >= 0 and max(v) <= Q and all(x <= y for x, y in zip(u[2:], v))

    def R(x, y, a):
        # Use the increasing function (a-1)*X*Y/((2+a)*Y+X)
        # with a=sqrt(2), X=(x/Q)^2 and Y=y/Q. Return floor(Q*value).
        den = (2 * Q + a) * y + x * x
        return (a - Q) * x * x * y // (Q * den) if den else 0

    low = sliding([R(x, Q - y, r) for x, y in zip(u[2:], v)], 0)
    high = sliding([R(y, Q - x, r + 1) + 1 for x, y in zip(u[2:], v)], 1)
    bot = [x - y * y // (Q - y) - 1 for x, y in zip(low, hi)]
    top = [x - y * y // (Q - y) for x, y in zip(high, lo)]
    assert len(bot) == len(top) == N and all(x <= y for x, y in zip(bot, top))
    return bot, top


def check(z, b, t, table_row):
    a = z.real
    assert a < 2 * nu
    mid = sum((x + y) * (z * i / d).exp() for i, (x, y) in enumerate(zip(b, t)))
    mid = mid * ((z / d).exp() - 1) / (z * (2 * Q))
    error = sum((y - x) * (a * i / d).exp() for i, (x, y) in enumerate(zip(b, t)))
    error = error * ((a / d).exp() - 1) / (a * (2 * Q))
    tail = 3 * ((a - 2 * nu) * L).exp() / (2 * nu - a)
    reserve = (1 - xi) / abs(z)
    imax, emax, tmax, lower = map(arb, table_row)
    assert abs(mid) < imax and error < emax and tail < tmax
    assert imax + emax + tmax < lower < reserve
    print("root", z, "midpoint term", mid)
    print("  size, error, tail, lower:", abs(mid), error, tail, reserve)
    print("  margin", reserve - abs(mid) - error - tail, flush=True)
    assert abs(mid) + error + tail < reserve


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this check without Python optimization (-O or -OO).")
    bounds()
    zs = list(roots())
    assert zs[2].real < 2 * nu < 2 * zs[0].real < zs[3].real
    print("parameters d L steps bits", d, L, 192, 384, flush=True)
    b, t = source()
    table = [
        ("0.004640", "0.000234", "1e-45", "0.17262"),
        ("0.009262", "0.001565", "1e-16", "0.05922"),
        ("0.004464", "0.024281", "0.002144", "0.03610"),
    ]
    for z, row in zip(zs[:3], table, strict=True):
        check(z, b, t, row)
    print("PASS")

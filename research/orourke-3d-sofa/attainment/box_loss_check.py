"""Exact comparisons for BOX_LOSS.md. Run with Python 3.9 or later."""

from fractions import Fraction as Q
from functools import cache
from math import isqrt


# Length, excluded volume, pitch, planar speed, angle parameter,
# cutoff for the gate's own slab, and charge to an arbitrary diagonal.
# All entries are in thousandths.
ROWS = (
    (2000, 210, 240, 970, 150, 430, 120),
    (2040, 220, 240, 970, 160, 430, 125),
    (2100, 242, 270, 962, 162, 450, 136),
    (2150, 255, 290, 957, 165, 460, 143),
    (2200, 272, 290, 957, 180, 460, 153),
)

A = Q(707107, 10**6)
HALF = Q(1, 2)
RIM = Q(415, 1000)
SECTOR = Q(38, 100)
CUT = Q(42, 100)


def check(v):
    if not v:
        raise ArithmeticError("failed comparison")


def root(x):
    n = 10**9
    return Q(isqrt(x.numerator*n*n // x.denominator), n)


def project(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def square_avg(x, y):
    """Integral of the squared positive part along a linear segment."""
    if x < y:
        x, y = y, x
    if x <= 0:
        return Q(0)
    if y >= 0:
        return (x*x+x*y+y*y)/3
    return x**3/(3*(x-y))


@cache
def projection(lo, hi):
    c1, s0 = project(lo)
    c0, s1 = project(hi)
    return c0, c1, s0, s1


def probability(lo, hi, u, v):
    """Lower bound on twice the average upper tail of a square projection.

    u and v are upper bounds at the two ends of an affine threshold.
    Only parameters through sqrt(2)-1 are needed, even in the last bin.
    """
    check(min(u, v) >= 0)
    c0, c1, s0, s1 = projection(lo, hi)
    if s0 == 0:
        error = (1-c0+s1)/2
        return max(0, 1-(u+v)-2*error)
    h = (c0+s0)/2
    b = (c1-s0)/2
    return max(0, (square_avg(h-u, h-v)-square_avg(b-u, b-v))/(c1*s1))


def estimate(m, cut, kind, t0, t1, p0, p1):
    r = root(1-p1*p1)
    check(r > 0 and 0 < cut < m/2 and r*(m-cut) > 2*A)
    total = Q(0)
    if kind in ("joint", "gate"):
        a = A-r*m/4
        total += cut*probability(t0, t1, a, a+r*cut/2)
    if kind in ("joint", "slab"):
        a = (HALF-(m/2-cut)*p0)/r
        b = (HALF+m*p1/2)/r
        total += (m-cut)*probability(t0, t1, a, b)
    return total


def cover(a, b, c, d, target, bound, depth=0):
    value = bound(a, b, c, d)
    if value >= target:
        return 1, depth
    check(depth < 36)
    if (b-a)*2 > d-c:
        t = (a+b)/2
        parts = (a, t, c, d), (t, b, c, d)
    else:
        t = (c+d)/2
        parts = (a, b, c, t), (a, b, t, d)
    x = cover(*parts[0], target, bound, depth+1)
    y = cover(*parts[1], target, bound, depth+1)
    return x[0]+y[0], max(x[1], y[1])


def verify(row):
    m, loss, p, k, t, cut, charge = (Q(i, 1000) for i in row)
    q = 1/(m-loss)
    check(0 < p < q < 1 and (1+p*m)**2 > 2)
    for x in (p, q):
        check(Q(2, 5)*(Q(2, 5)*root(1-x*x)-HALF+x*m/2) > x*loss)
    check(0 < k <= root(1-p*p) and p*m < 1)
    check(k*k > 2*p*p and (m-loss)*k > 2*A)
    cx, sx = project(SECTOR)
    check(0 < t < SECTOR and k*k*(cx*cx-sx*sx) > p*p)

    def test(kind, start, pitch, cost, split):
        def bound(*args):
            return estimate(m, split, kind, *args)
        return cover(start, RIM, pitch, p, cost, bound)

    joint = test("joint", t, Q(0), loss, cut)
    # The gate alone has its weakest estimate at the largest pitch.
    gate = test("gate", Q(0), p, charge, CUT)
    slab = test("slab", SECTOR, Q(0), loss-charge, CUT)

    c, s = project(t)
    r = k*m/4
    d = A-r
    check(0 < s < c and 0 < d < r < A and m*m < 8)
    check(8*d*d <= 1-2*c*s and c-s <= 2*r)
    tail = max(max(0, HALF-r)**2/2, max(0, (c+s)/2-r)**3/(6*c*s))
    pair = 2/k*(c/3-d+4*d**3/3-4*tail)
    check(pair > loss)
    return joint, gate, slab, int((pair-loss)*10**6)


if __name__ == "__main__":
    check(2*A*A > 1 and (1+RIM)**2 > 2 and RIM < 1)
    for data in ROWS:
        print(data[0], *verify(data), flush=True)

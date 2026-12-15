"""Rational scalar certificate for the affine axial bound in ROOF.md."""

from fractions import Fraction as Q
from math import isqrt

# Each entry is (mean length, slope bound, pitch cutoff), all in thousandths.
ROWS = (
    (2092, 165, 186),
    (2091, 175, 186),
    (2090, 180, 186),
    (2087, 200, 186),
    (2084, 220, 190),
    (2080, 250, 190),
    (2078, 270, 190),
    (2072, 300, 194),
    (2068, 320, 210),
    (2064, 350, 220),
    (2050, 425, 220),
    (2025, 540, 240),
    (2003, 650, 250),
)
V = Q(19294, 10000)
A = Q(707107, 10**6)
GRID = 4000
STOP = 3400
SCALE = 10**8


def check(claim):
    if not claim:
        raise ArithmeticError("failed bound")


def root(x):
    return Q(isqrt(SCALE**2 * x.numerator // x.denominator), SCALE)


def conditional_mean(t):
    triangle = root(Q(1, 4) - 4 * t / 9)
    u = 1 / (24 * t)
    v = (1 - t) / 2 - u
    trapezoid = u + v if v <= u else 2 * root(u * v)
    return min(triangle, trapezoid)


def lines():
    # Bound E[(r Z - w)_+] from below. The code computing the
    # maximum in each bin uses integer arithmetic with one denominator.
    for i in range(1, 101):
        t = Q(i, 200)
        yield i, i * int(SCALE * conditional_mean(t))


LINES = list(lines())


def low(w, r=Q(1)):
    check(r > 0)
    x = r.numerator * w.denominator
    y = abs(w.numerator) * r.denominator * SCALE
    z = max(a * x - b * y for b, a in LINES)
    return max(Q(0), -w) + Q(max(0, z), 200 * SCALE * r.denominator * w.denominator)


def high(w, r=Q(1)):
    check(r > 0)
    t = abs(w) / r
    v = max(max(Q(0), Q(1, 2) - t)**2 / 2, max(Q(0), A - t)**3 / 3)
    return max(Q(0), -w) + r * v


def verify(row):
    h, t, cutoff = (Q(k, 1000) for k in row)
    budget = h - V
    ell = Q(isqrt(int((1 - cutoff**2) * 10**10)), 10**5)
    check(ell**2 <= 1 - cutoff**2)
    m = h - A * t
    check(ell * m > 2 * A and (h + A * t)**2 < 8)
    check(2 * A < V * ell)
    pitch_max = Q(52, 100)
    check(V * pitch_max > 1)
    correction = 2 * high((1 + cutoff * m) / 2, root(1 - cutoff**2) + Q(1, SCALE))
    for p in (cutoff, pitch_max):
        lhs = Q(2, 5) * (Q(2, 5) * root(1 - p*p) - Q(1, 2) + p*m/2)
        check(lhs - correction > p * budget)

    z = ell * h
    left, right = 2 - ell * t, 2 + ell * t
    j = Q(STOP, GRID)
    margin = 2 * low(A-j) - high(z-2*j, right) - budget
    for k in range(STOP):
        j0, j1 = Q(k, GRID), Q(k+1, GRID)
        a, b = 2*A + 2*j1 - z, z - 2*j1
        # Minimize the *difference* for the fixed endpoints a,b.
        radius = left if a <= b else right
        loss = 2 * low(A-j0) + low(a, radius) - high(b, radius)
        margin = min(margin, loss - budget)
    check(margin > 0)
    return int(margin * 10**6)


def verify_intervals():
    h, t, cutoff = Q(213, 100), Q(275, 1000), Q(34, 100)
    m = h - A * t
    check((1 + cutoff*m)**2 > 2)
    for p in (cutoff, Q(52, 100)):
        check(Q(2, 5)*(Q(2, 5)*root(1-p*p) - Q(1, 2) + p*m/2) > p*(h-V))
    short, long = Q(17, 10), Q(205, 100)
    for pitch, l, cost in [(Q(52, 100), Q(85, 100), Q(2645, 10000)),
                           (cutoff, Q(94, 100), Q(2386, 10000))]:
        check(l*l + pitch*pitch < 1 and l*short > 2*A and long*long < 8)
        savings = low(A-l*long/4) - high(A+l*(long/4-short/2))
        check(long - short - 4*savings/l < cost)


if __name__ == "__main__":
    check(2 * A**2 > 1)
    verify_intervals()
    for row in ROWS:
        print(*row, "diagonal surplus in millionths", verify(row))

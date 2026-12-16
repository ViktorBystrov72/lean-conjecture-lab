"""Check the low-density expansion and enclose the first Scorer zero.

See Inner.tex. The finite row checks are separate from the proof of the
uniform expansion. The last test uses Arb to certify the displayed constants.
"""

from fractions import Fraction
from math import comb, factorial

from flint import acb, arb, ctx

from arrays import row


def log_row(n, order):
    """Logarithm of z^n R_n(1/z-1) through the specified order."""
    r = row(n)
    p = [sum(r[i] * comb(i, n-j) * (-1)**(i-n+j) for i in range(n-j, n+1))
         if j <= n else 0 for j in range(order+1)]
    assert p[0] == 1
    g = [Fraction(0)]
    for j in range(1, order+1):
        g.append(p[j] - sum(i*g[i]*p[j-i] for i in range(1, j)) / Fraction(j))
    return g


def coefficients():
    order = 8
    logs = [log_row(n, order) for n in range(2*order+3)]
    for n, g in enumerate(logs):
        assert g[1] == 0 and g[2] == -comb(n, 3)
        assert g[3] == 2*comb(n+1, 4) + 3*comb(n, 4)
        assert g[4] == (-9*comb(n+1, 5) - 6*comb(n, 5) + 10*comb(n, 6)
                        - Fraction(comb(n, 3)**2, 2))
    leading = []
    for j in range(2, order+1):
        values = [g[j] for g in logs]
        for _ in range(j+1):
            values = [b-a for a, b in zip(values, values[1:])]
        assert len(set(values)) == 1
        leading.append(values[0] / factorial(j+1))
    assert leading[:3] == [Fraction(-1, 6), Fraction(5, 24), Fraction(-1, 4)]
    print("Leading pressure coefficients:", *leading)


def scorer(s):
    """Phi(s) and its derivative for |s| < 4. Use 160 terms of each."""
    assert abs(s) < 4
    third = arb(1)/3
    root = arb(6)**third
    c = [root * third.gamma()/3, root**2 * (2*third).gamma()/3, arb(1)]
    for j in range(3, 161):
        c.append(2*c[j-3] / (j*(j-1)))
    tail = arb(0, arb(2)**-140)
    v = d = acb(0)
    for j in reversed(range(160)):
        v = v*s + c[j]
        d = d*s + (j+1)*c[j+1]
    return v + acb(tail, tail), d + acb(tail, tail)


def first_pair():
    ctx.prec = 200
    z = acb("1.04786713247549870893754980611", "3.11621524622026285061264392167")
    radius = arb("1e-26")
    v, d = scorer(z)
    assert z.real > radius and z.imag > radius and 3+radius < abs(z) < 4-radius
    assert abs(v) + 2**20 * radius**2 < radius * abs(d)
    # Phi''(zeta) = 2 and Phi''''(zeta) = 4(Phi'(zeta) + zeta).
    zeta = z + acb(arb(0, radius), arb(0, radius))
    change = arb(0, 2**21 * radius)
    derivative = d + acb(change, change)
    first = -arb(5)/6 * (1 + zeta/derivative)
    assert abs(first - acb("0.48361304415624", "-3.39927621265323")) < arb("1e-14")
    print("First zero:", zeta)
    print("First correction:", first)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this check with assertions enabled.")
    coefficients()
    first_pair()
    print("PASS")

"""Independent rational tests for the section inequality in SLAB_ENERGY.md.

Direct integration of the minimum of affine lines is compared with the
derivative measure and the Dirichlet integral. The curves are polygonal
with common linear tails. No floating point operations are used.
"""

from fractions import Fraction as F
from itertools import product


def slope(s, v, i, j):
    return (v[j]-v[i])/(s[j]-s[i])


def energy(s, v):
    return sum((b-a)**2/(t-r) for a, b, r, t in zip(v, v[1:], s, s[1:]))


def graph_integral(s, v, first, last):
    """Integrate the lower envelope in Y by all line intersections."""
    points = {first, last}
    for i in range(len(s)):
        for j in range(i):
            y = slope(s, v, j, i)
            if first < y < last:
                points.add(y)
    cuts = sorted(points)

    def roof(y):
        return min(z-t*y for t, z in zip(s, v))

    values = [roof(y) for y in cuts]
    return sum((b-a)*(u+v)/2 for a, b, u, v in
               zip(cuts, cuts[1:], values, values[1:]))


def envelope(s, v):
    """An independent monotone-chain computation of the lower hull."""
    indices = []
    for i in range(len(s)):
        while len(indices) >= 2:
            j, k = indices[-2:]
            if slope(s, v, j, k) < slope(s, v, k, i):
                break
            indices.pop()
        indices.append(i)
    return [s[i] for i in indices], [v[i] for i in indices]


def test(s, a, g):
    d = [slope(s, a, i, i+1) for i in range(len(s)-1)]
    assert d == sorted(d)
    v = [x+y for x, y in zip(a, g)]
    assert v[:2] == a[:2] and v[-2:] == a[-2:]
    sh, vh = envelope(s, v)
    assert slope(sh, vh, 0, 1) == d[0]
    assert slope(sh, vh, -2, -1) == d[-1]
    change = (graph_integral(s, v, d[0], d[-1])
              - graph_integral(s, a, d[0], d[-1]))
    measure = sum((y-x)*b for x, y, b in zip(d, d[1:], g[1:]))
    estimate = measure-energy(s, g)/2
    assert change >= estimate
    assert 2*change == energy(s, a)-energy(sh, vh)
    assert 2*(change-estimate) == energy(s, v)-energy(sh, vh)
    return change > estimate


def main():
    count = strict = 0
    for knots in [(-6, -3, -2, 0, 1, 2, 5), (-8, -4, -1, 0, 2, 4, 9)]:
        s = list(map(F, knots))
        for alpha, beta in [(F(0), F(0)), (F(1, 2), F(-1, 3))]:
            a = [t*t/2 + alpha*abs(t)+beta*t+F(1, 7) for t in s]
            for steps in product(range(-2, 3), repeat=3):
                g = [F(0), F(0), *(F(n, 2) for n in steps), F(0), F(0)]
                strict += test(s, a, g)
                count += 1
    assert 0 < strict < count
    print(f"Checked {count} polygonal sections with exact fractions.")
    print(f"Strict inequalities {strict}, equalities {count-strict}.")


if __name__ == "__main__":
    main()

"""Exact width-five identities for the line theorem in Numerator.tex.

All polynomials are over Z or Q. A marked row is inserted already filled
by A. The matrix B selects steps filling exactly two slots.
"""

from itertools import combinations
from math import prod

from flint import fmpq, fmpq_mat, fmpq_poly, fmpz_mpoly_ctx


N = 32


def transitions():
    for col in range(N):
        mask = col >> 1
        free = [i for i in range(5) if not (mask >> i) & 1]
        forced = [] if col & 1 else [5]
        for count in range(3-len(forced)):
            for added in combinations(free, count):
                row = mask + sum(1 << i for i in added)
                yield row, col, forced + [4-i for i in added]


def matrix(zero):
    return [[zero]*N for _ in range(N)]


def dot(row, v):
    return sum(a*b for a, b in zip(row, v) if a and b)


def apply(m, v):
    return [dot(row, v) for row in m]


def adjugates(m, one, zero, integral=False):
    """Yield the coefficients of adj(I-zM) by columns and det(I-zM)."""
    cols = matrix(zero)
    for i in range(N):
        cols[i][i] = one
    yield cols, one
    for j in range(1, N+1):
        cols = [apply(m, v) for v in cols]
        total = -sum((cols[i][i] for i in range(N)), start=zero)
        coeff = total // j if integral else total / j
        assert coeff*j == total
        for i in range(N):
            cols[i][i] = cols[i][i] + coeff
        yield cols, coeff


def width_five():
    ctx = fmpz_mpoly_ctx.get(("a", "b", "c", "d", "e", "f"))
    w = a, b, c, d, e, f = ctx.gens()
    zero, one = ctx.constant(0), ctx.constant(1)
    m = matrix(zero)
    for row, col, indices in transitions():
        m[row][col] = prod((w[i] for i in indices), start=one)
    # z^5 U_5 = ct adj(I-zM) E_5.
    coeffs = adjugates(m, one, zero, integral=True)
    total = sum(w)
    u = {
        0: one,
        3: a*b*f+a*c*e+a*e*f+b*d*f,
        4: a*f*((c+d)*total-3*c*d),
        6: a*f*(-a*c*d*f+a*c*e**2-a*d**2*e+b**2*d*f-b*c**2*f),
        7: (a*f)**2*(b*d+c*e-c*d)*total,
        9: -(a*f)**2*(a*f*(b+e)*(b*e+c*d)+b*e*(a*d**2+c**2*f)),
        12: -(a*f)**4*b*e*(b*e+c*d),
    }
    for i in range(18):
        cols, _ = next(coeffs)
        assert cols[-1][0] == u.get(i-5, zero)
    print("U_5 in six variables PASS")


def order(g):
    return next(i for i in range(g.degree()+1) if g[i])


def leading(v, exponent):
    assert all(not t or order(t) >= exponent for t in v)
    return [t[exponent] if t else 0 for t in v]


def gradients():
    x = fmpq_poly([0, 1])
    zero, one = fmpq_poly([]), fmpq_poly([1])
    s = fmpq(3, 4)
    p = x*(s-x)
    w = (x, zero, s-x, zero, None, -s)

    def entry(indices):
        # Multiply by p once, including when the weight -4/p occurs.
        factor = -4 if 4 in indices else p
        return factor * prod((w[i] for i in indices if i != 4), start=one)

    m, a, b = (matrix(zero) for _ in range(3))
    derivatives = [matrix(zero) for _ in range(6)]
    for row, col, indices in transitions():
        t = entry(indices)
        m[row][col] = t
        if row < 16:
            a[row+16][col] = t
        if len(indices) == 2:
            b[row][col] = t
        for i in indices:
            derivatives[i][row][col] = entry([j for j in indices if j != i])

    # H = p(I-M). The adjugate of H is minus the coefficient at z^31
    # of adj(I-zH). The products below use polynomial numerators only.
    h = [[-t for t in row] for row in m]
    for i in range(N):
        h[i][i] += p
    gen = adjugates(h, one, zero)
    for _ in range(N):
        cols, _ = next(gen)
    _, delta = next(gen)
    y = [-v[0] for v in cols]
    v = [-t for t in cols[-1]]
    assert order(delta) == 29 and all(delta(j) for j in range(1, 7))
    assert not v[0] and not dot(y, v)
    early = [p*dot(y, apply(d, v)) for d in derivatives]
    assert [order(g) for g in early] == [60, 62, 61, 61, 62, 61]
    assert fmpq_mat([[g(j) for g in early] for j in range(1, 7)]).rank() == 6
    print("first six gradients PASS")

    right = apply(a, v)
    for _ in range(5):
        right = apply(m, right)
    left = apply(list(zip(*b)), y)
    assert order(dot(y, right)) == 66
    l = [t/delta[29] for t in leading(left, 29)]
    r = [t/(s**5*delta[29]) for t in leading(right, 35)]
    assert {i: q for i, q in enumerate(r) if q} == {
        1: fmpq(3, 16), 3: fmpq(9, 64), 5: fmpq(9, 64), 7: fmpq(27, 256),
    }
    assert dot(l, r) == -fmpq(1, 4)
    m0 = [[t[0]/s for t in row] for row in m]
    assert apply(m0, r) == [-4*t/s for t in r]
    print("long-offset leading vectors PASS")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this check with assertions enabled.")
    width_five()
    gradients()

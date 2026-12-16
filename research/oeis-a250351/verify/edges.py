"""Check the pencil minors and the binary specialization in Numerator.tex.

The integer check interpolates the full adjugate entry in a_m before
reducing modulo two. It does not use the word rules in the proof.
"""

from fractions import Fraction
from itertools import permutations
from math import prod

from flint import fmpz_mat, nmod_poly

from pencil import P, WEIGHTS, operators


def permanent(b):
    m = len(b)-1
    u = [1] + [-x for x in b[1:m]] + [b[m]]
    return sum(prod(u[2*i-j] if 0 <= 2*i-j <= m else 0
                    for i, j in enumerate(perm, start=1))
               for perm in permutations(range(1, m)))


def adjugate(matrix):
    """Return ct adj(xI-matrix) E by the rank-one determinant formula."""
    original = matrix.charpoly()
    matrix[matrix.nrows()-1, 0] += 1
    return original - matrix.charpoly()


def pencil_roots(m, sign):
    n = 1 << m
    a = WEIGHTS[:m]
    b = [1] + [37*t for t in a]
    b[m] *= sign
    s, delta, _ = operators((1,) + a)
    _, _, j = operators(b)
    f = adjugate((s + delta) * j.inv()) * int(j.det())
    assert f.degree() == n-m-1
    assert not any(f[i] for i in range(m-1)) and f[m-1]
    assert not any(f[i] for i in range(m, n, 2))
    assert f.gcd(f.derivative()).degree() == m-2
    lead = pow(b[m], n//2-m, P)*permanent(b) % P
    assert int(f[f.degree()]) in (lead, (-lead) % P)
    print(f"m={m} sign={sign} permanent and nonzero simple roots PASS")


def integer_pencil(m, d, alpha):
    """Compute f_m over Z, up to a fixed sign, at the binary test weights."""
    n = 1 << m
    a = [1, d] + [0]*(m-4) + [1, alpha]
    # Construct A and alpha J^(-1) directly in the subset basis.
    op, inv = fmpz_mat(n, n), fmpz_mat(n, n)
    for j in range(n):
        for i, weight in enumerate(a):
            if not j & (1 << i):
                op[j | (1 << i), j] = weight
        if j < n//2:
            inv[2*j, j] = alpha
        else:
            mask = 2*j-n
            op[mask, j] = 1
            inv[mask+1, j] = 1
            for i in range(1, m):
                if not mask & (1 << i):
                    inv[mask | (1 << i), j] = -a[i-1]
    g = adjugate(op * inv)
    # Undo x -> alpha*x and det(J) = +/- alpha^(n/2).
    row = []
    for i in range(m-1, n-m, 2):
        value = Fraction(alpha)**(i+1-n//2) * int(g[i])
        assert value.denominator == 1
        row.append(value.numerator)
    return row


def interpolate(rows, r):
    """First r+1 coefficients from values at 1,2,... by forward differences."""
    result = [[0]*len(rows[0]) for _ in range(r+1)]
    basis = [Fraction(1)] + [Fraction(0)]*r
    for step in range(1, len(rows)+1):
        for i, coeff in enumerate(basis):
            for j, value in enumerate(rows[0]):
                result[i][j] += coeff * value
        rows = [[b-a for a, b in zip(x, y)] for x, y in zip(rows, rows[1:])]
        # binom(x-1,step) = binom(x-1,step-1)*(x-step)/step
        basis = [-basis[0]] + [basis[i-1]/step-basis[i] for i in range(1, r+1)]
    assert all(not any(row) for row in result[:r])
    assert all(c.denominator == 1 for c in result[r])
    return [int(c) for c in result[r]]


def binary(m):
    r = m-2
    e = (1 << (m-2)) - m + 1
    for d in (0, 1):
        # The minor has size 2^m-1, with entries affine in alpha.
        rows = [integer_pencil(m, d, alpha) for alpha in range(1, (1 << m)+1)]
        coeffs = interpolate(rows, r)
        assert not any(coeffs[:e]) and not any(coeffs[e+r+1:])
        f = nmod_poly(coeffs[e:e+r+1], 2)
        assert f.degree() == r and not any(f[i] for i in range(2, r))
        assert f[r] == 1
        if r == 2:
            assert f[1] == 1 and f[0] == 1-d
        elif d == 0:
            assert f[1] == 0
        elif r % 2 == 0:
            assert f[1] == 1
        if d == 0:
            assert f[0] == 1
        if d == (1-r % 2):
            assert f.gcd(f.derivative()).degree() == 0
        print(f"m={m} d={d} binary polynomial {f} PASS")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this check with assertions enabled.")
    for length in range(2, 9):
        for epsilon in (1, -1):
            pencil_roots(length, epsilon)
    for length in range(4, 7):
        binary(length)

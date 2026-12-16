"""Compare the small-root polynomial with the full weighted transfer.

See the pencil and endpoint calculation in Galois.tex. The interpolation
uses the bound deg_{w_k} det(X I - M_k) <= 2^(k-1), since w_k occurs
only in the columns whose first bit is absent.
"""

from itertools import combinations, permutations
from math import prod

from flint import nmod_mat


P = 65521
WEIGHTS = (5, 7, 11, 13, 19, 23, 29, 31, 37)


def transfer(weights, prime=P):
    k = len(weights)-1
    matrix = nmod_mat(1 << k, 1 << k, prime)
    for mask in range(1 << k):
        occupied = mask >> 1
        free = [i for i in range(k) if not (occupied >> i) & 1]
        forced = 1 if mask & 1 else weights[k]
        for count in range(2 + (mask & 1)):
            for added in combinations(free, count):
                target = occupied + sum(1 << i for i in added)
                matrix[target, mask] = forced * prod(weights[k-1-i] for i in added)
    return matrix


def gradients(k):
    """Differentiate the full determinant one column at a time."""
    n = 1 << k
    identity = nmod_mat(n, n, P)
    for i in range(n):
        identity[i, i] = 1
    half = pow(2, -1, P)
    root = next(i for i in range(P) if (i*i-i+1) % P == 0)
    u = [1, 3*half % P, 9*half**2 % P]
    for _ in range(3, k+1):
        u.append(half*(3*u[-1]-u[-3]) % P)
    # A+B+C = 3/2 and ABC = 1/2 for these triples.
    for a, b, c in permutations((half, root, 1-root)):
        for j in range(k-1):
            weights = [0]*(k+1)
            weights[j:j+3] = [a, b, c]
            matrix = identity - transfer(weights)
            assert matrix.det() == 0
            expected = [b*c-1, a*c-1, a*b-1]
            for r in range(1, j+1):
                expected.insert(0, b*c*u[r]+(a*b+3*half*(a*c-1))*u[r-1]-1)
            for r in range(1, k-j-1):
                expected.append(a*b*u[r]+(b*c+3*half*(a*c-1))*u[r-1]-1)
            assert len(expected) == k+1
            for i, value in enumerate(expected):
                weights[i] += 1
                delta = identity - transfer(weights) - matrix
                weights[i] -= 1
                total = 0
                for col in range(n):
                    copy = nmod_mat(matrix)
                    for row in range(n):
                        copy[row, col] = delta[row, col]
                    total += int(copy.det())
                assert (total-value) % P == 0
    print(f"k={k} gradient checks PASS")


def operators(a):
    """Multiplication by S, right descent and N for a_i = w_{k-1-i}."""
    m = len(a)-1
    n = 1 << m
    s, delta, tau, d = (nmod_mat(n, n, P) for _ in range(4))
    for j in range(n):
        for i in range(m):
            if not (j >> i) & 1:
                s[j | (1 << i), j] = a[i+1]
        (d if j & 1 else tau)[j >> 1, j] = 1
        if j & (n >> 1):
            delta[(2*j) % n, j] = 1
    return s, delta, a[0]*tau + s*d


def pencil(k):
    """The operator R*N*A^(-1) in the determinant before degree scaling."""
    right, left = WEIGHTS[0], WEIGHTS[k-1]
    s, delta, operator = operators(WEIGHTS[k-1:0:-1])
    return right * operator * (delta + left*right*s).inv()


def check(k):
    n = 1 << (k-2)
    g = pencil(k).charpoly()
    assert g.degree() == n and g[0] and g.gcd(g.derivative()).degree() == 0
    assert all(g[i] == 0 for i in range(1, n, 2))
    if k <= 6:
        old = transfer(WEIGHTS[:k]).charpoly()
        unit = old[n//2]
        assert unit
        # Read det(XI-M_k) at 2*n+1 distinct endpoint weights.
        values = []
        for t in range(2*n+1):
            f = transfer(WEIGHTS[:k]+(t,)).charpoly()
            assert all(f[i] == 0 for i in range(n))
            values.append([int(f[n+i]) for i in range(3*n//2+1)])
        vandermonde = nmod_mat([[pow(i, j, P) for j in range(2*n+1)]
                                for i in range(2*n+1)], P)
        coeffs = vandermonde.inv() * nmod_mat(values, P)
        # t = eta*s^3 and X = s^2. The minimum weight is 3*n.
        for i in range(3*n//2+1):
            for j in range(n+1):
                if 2*i + 3*j < 3*n:
                    assert coeffs[j, i] == 0
                elif 2*i + 3*j == 3*n:
                    assert coeffs[j, i] == unit * g[n-j]
        print(f"k={k} leading polynomial and simple roots PASS")
    else:
        print(f"k={k} simple roots PASS")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this check with assertions enabled.")
    for width in range(2, 6):
        gradients(width)
    for width in range(3, 10):
        check(width)

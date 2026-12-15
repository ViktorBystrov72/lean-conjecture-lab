"""Finite-field consistency checks for the four tests in Transfer.tex.

Bit zero is the first position. Matrices act on columns.
Put results/oeis-a250351 on PYTHONPATH to use the original transfer.
"""

from itertools import combinations, product
from math import prod

from arrays import Transfer
from flint import nmod_mat


def identity(n, p):
    a = nmod_mat(n, n, p)
    for i in range(n):
        a[i, i] = 1
    return a


def transfer(k, p):
    a = nmod_mat(1 << k, 1 << k, p)
    for j, targets in enumerate(Transfer(k).targets):
        for i in targets:
            a[i, j] = 1
    return a


def invisible(a):
    """Nullity after imposing zero constant coefficient."""
    ct = [1] + [0] * (a.ncols() - 1)
    return a.ncols() - nmod_mat(a.tolist() + [ct], a.modulus()).rank()


def deletion(m, i, p):
    # Set x_{i+1} to zero and close the gap.
    a = nmod_mat(1 << (m - 1), 1 << m, p)
    for j in range(1 << (m - 1)):
        lo = j % (1 << i)
        a[j, lo + 2 * (j - lo)] = 1
    return a


def check_deletions(k, p, lam, dim):
    m = k - 1
    d = transfer(m, p)
    rows = []
    for h in range(1, m + 1):
        lhs = pow(lam, h, p) * deletion(m, m - h, p)
        rhs = deletion(m, m - 1, p) * d**h
        rows.extend((lhs - rhs).tolist())
    assert (1 << m) - nmod_mat(rows, p).rank() == 1 + dim


def word_terms(k, word):
    """Terms of T as (output, coefficient, exponent in the partition matrix)."""
    v = word >> 1
    if word & 1:
        yield v, 1, 0
        return
    free = [1 << i for i in range(k) if not v & (1 << i)]
    r = len(free)
    for length in range(0, r + 1, 2):
        for b in combinations(range(1, r + 1), length):
            weight = (-1) ** (length // 2) * (r + 1 - max(b, default=0))
            yield v | sum(free[j - 1] for j in b), weight, 1 + length


def words(k, p, matrix):
    """Check MU = UT, constructing U by multiplication in the square-zero ring."""
    n = 1 << k
    t, u = nmod_mat(n, n, p), nmod_mat(n, n, p)
    for j in range(n):
        for i, weight, _ in word_terms(k, j):
            t[i, j] = weight
        column = {j: 1}
        for pos in range(k):
            if j & (1 << pos):
                continue
            # Multiply by f(s_{pos+1}). Its nonconstant terms have size 1 or 2.
            for mask, count in list(column.items()):
                free = [1 << i for i in range(pos + 1) if not mask & (1 << i)]
                for size in (1, 2):
                    for bits in combinations(free, size):
                        target = mask | sum(bits)
                        column[target] = column.get(target, 0) + count
        for i, weight in column.items():
            u[i, j] = weight
    assert u.det() == 1 and matrix * u == u * t
    return t


def partition(word):
    parts = []
    while word:
        if not word & 1:
            parts.append(word.bit_count())
        word >>= 1
    return tuple(parts)


def check_partitions(k, p, lam, matrix, dim):
    z = pow(lam, -1, p)
    n = 1 << k
    classes = {partition(2 * i): i for i in range(n // 2)}
    assert len(classes) == n // 2 and classes[()] == 0
    reduced = identity(n // 2, p)
    for i in range(n // 2):
        for v, weight, exponent in word_terms(k, 2 * i):
            j = classes[partition(v)]
            reduced[i, j] -= weight * pow(z, exponent, p)
    full = identity(n, p) - z * matrix
    assert reduced.det() == full.det()
    # The (empty, full) entry of adj(I-zM) is z^k P(z).
    numerator = nmod_mat([row[1:] for row in reduced.tolist()[1:]], p).det()
    cofactor = -nmod_mat([row[1:] for row in full.tolist()[:-1]], p).det()
    assert pow(z, k, p) * numerator == cofactor
    assert invisible(reduced) == dim


def check_grid(k, p, imaginary, t):
    assert (imaginary**2 + 1) % p == 0
    grid = list(product((-1, 0, 1), repeat=k))
    index = {b: i for i, b in enumerate(grid)}
    w, f = nmod_mat(3**k, 3**k, p), nmod_mat(3**k, 2**k, p)
    for i, b in enumerate(grid):
        u = [imaginary * sum(b[j:]) for j in range(k)]
        for word in range(2**k):
            f[i, word] = prod(x for j, x in enumerate(u) if word & (1 << j)) % p
        d = b[1:] + (0,)
        w[i, index[d]] = 1 + u[0]
        for j, x in enumerate(d):
            for sign in (-1, 1):
                if x != sign:
                    step = d[:j] + (x + sign,) + d[j + 1 :]
                    w[i, index[step]] = (1 - sign * x) * pow(2, -1, p)
    assert w * f == f * t.transpose()
    joined = [a + b for a, b in zip(f.tolist(), (w**k).tolist())]
    assert f.rank() == nmod_mat(joined, p).rank() == 2**k
    assert list(w.charpoly()) == [0] * (3**k - 2**k) + list(t.charpoly())


def check_quadratic(k, p, a, dim):
    """Solve for Z and C, then test the short polynomial kernel of C(t)."""
    m = k - 2
    n = 1 << m
    ends = 1 | (1 << (k - 1))
    pi = nmod_mat(identity(4 * n, p).tolist()[: 2 * n : 2], p)
    rows = [row for i, row in enumerate(a.tolist()) if i & ends != ends]
    # The first n rows are the prescribed projection. All other rows vanish.
    system = nmod_mat(pi.tolist() + rows, p)
    lift = nmod_mat([row[:n] for row in system.inv().tolist()], p)
    assert pi * lift == identity(n, p)
    output = (a * lift).tolist()
    c = nmod_mat([output[ends | (2 * i)] for i in range(n)], p)
    assert invisible(c) == dim and n - c.rank() == 4 * n - a.rank()
    if m == 0:
        assert dim == 0
        return
    s = nmod_mat(n, n, p)
    for j in range(n):
        for i in range(m):
            if not j & (1 << i):
                s[j | (1 << i), j] = 1
    c1 = s * c - c * s
    c2 = (s * c1 - c1 * s) * pow(2, -1, p)
    assert s * c2 == c2 * s
    # Multiplication by C(t) from degree < m to degree < m+2.
    blocks = nmod_mat((m + 2) * n, m * n, p)
    for degree in range(m):
        for off, coefficient in enumerate((c, c1, c2)):
            for i, j in product(range(n), repeat=2):
                blocks[(degree + off) * n + i, degree * n + j] = coefficient[i, j]
    assert (blocks.rank() < m * n) == (dim > 0)


def check(k, p, lambdas, imaginary=None):
    matrix = transfer(k, p)
    t = words(k, p, matrix)
    if imaginary is not None:
        check_grid(k, p, imaginary, t)
    for lam in lambdas:
        a = lam * identity(1 << k, p) - matrix
        dim = invisible(a)
        check_deletions(k, p, lam, dim)
        check_partitions(k, p, lam, matrix, dim)
        check_quadratic(k, p, a, dim)
        if (k, p, lam) == (4, 79, 24):
            assert dim == 1
        print(f"k={k} p={p} lambda={lam} invisible dimension={dim} PASS")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this check without Python optimization (-O or -OO).")
    for k in range(2, 6):
        check(k, 65521, (2, 5), imaginary=24297)
    # A nonzero kernel after reduction. The grid needs a square root of -1.
    check(4, 79, (24,))

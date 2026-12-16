"""Enclose powers of the subset transfer without storing 2**k entries.

The first two functions propose vectors in tensor train form. Everything
after quantization uses integer matrices and rational bounds. See Threshold.tex.
"""

from fractions import Fraction
from math import isqrt

import numpy as np
from flint import fmpz_mat


def advance(train, k, a, c):
    """Apply the transfer, scaling each occupied free bit by 1/a."""
    if len(train) < k:
        # The omitted prefix is occupied. The outgoing bit belongs to it.
        left = np.ones((1, 3))
    else:
        u, v = train[0][0]
        left = np.concatenate([u + a*v, u + a*v, a*v])[None, :] / c
        train = train[1:]
    out = []
    for site in train:
        l, _, r = site.shape
        z = np.zeros((3*l, 2, 3*r))
        for h in range(3):
            z[h*l:(h+1)*l, :, h*r:(h+1)*r] = site
            if h:
                z[h*l:(h+1)*l, 1, (h-1)*r:h*r] = site[:, 0] / a
        out.append(z)
    out.append(np.array([[1., 0], [0, 1/a], [0, 0]])[:, :, None])
    out[0] = (left @ out[0].reshape(left.shape[1], -1)).reshape(1, 2, -1)
    return out


def compress(train, tol):
    """Orthogonalize from the right, then truncate from the left."""
    for j in range(len(train)-1, 0, -1):
        l, _, r = train[j].shape
        q, upper = np.linalg.qr(train[j].reshape(l, 2*r).T)
        train[j] = q.T.reshape(-1, 2, r)
        train[j-1] = train[j-1] @ upper.T
    for j in range(len(train)-1):
        l, _, r = train[j].shape
        u, s, v = np.linalg.svd(train[j].reshape(2*l, r), full_matrices=False)
        keep = max(1, np.count_nonzero(s >= tol*s[0]))
        train[j] = u[:, :keep].reshape(l, 2, keep)
        after = (s[:keep, None]*v[:keep]) @ train[j+1].reshape(r, -1)
        train[j+1] = after.reshape(keep, 2, -1)


GRID = 1 << 60
ROOT = 1 << 68


def quantize(train):
    """An exact vector. Each bit selects an integer matrix divided by GRID."""
    result = []
    rows = 1
    for site in train:
        assert site.shape[:2] == (rows, 2)
        rows = site.shape[2]
        z = np.rint(site*GRID)
        result.append(tuple([[int(x) for x in row] for row in z[:, b]] for b in (0, 1)))
    assert rows == 1
    return result


def empty(train):
    """Read the all-zero word in a train with no forced prefix."""
    row = fmpz_mat([[1]])
    for absent, _ in train:
        row = row * fmpz_mat(absent)
    return Fraction(int(row[0, 0]), GRID**len(train))


def upper(matrix, denominator):
    """Round a symmetric matrix upwards in the positive semidefinite order."""
    n = matrix.nrows()
    assert n == matrix.ncols()
    entries = [int(x) // denominator for x in matrix.entries()]
    for i in range(0, n*n, n+1):
        entries[i] += n
    return fmpz_mat(n, n, entries)


def direct_sum(old, new, a, bit):
    """Numerator of one site of the residual. Denominator a*GRID."""
    r = len(old[0][0])
    s = len(new[0][0])
    rows = []
    for h in range(3):
        for zero, selected in zip(old[0], old[bit], strict=True):
            row = [0] * (3*r + s)
            row[h*r:(h+1)*r] = [a*x for x in selected]
            if bit and h:
                row[(h-1)*r:h*r] = zero
            rows.append(row)
    for selected in new[bit]:
        rows.append([0] * (3*r) + [a*x for x in selected])
    return fmpz_mat(rows)


def residual(k, old, new, a, divisor):
    """Bound the Euclidean error in scaled coordinates by a Gram contraction."""
    assert divisor > 0
    if len(old) == k:
        u, v = old[0]
        full = [a*x for x in v[0]]
        both = [x+y for x, y in zip(u[0], full, strict=True)]
        d = divisor.numerator * GRID
        left = [-x*divisor.denominator for x in both + both + full] + [d]
        old = old[1:]
    else:
        d = 1
        left = [-1, -1, -1, 1]
    assert len(new) == len(old) + 1 <= k
    row = fmpz_mat([left])
    gram = upper((row.transpose() * row) * ROOT**2, d**2)
    for i, site in enumerate(new):
        terms = []
        for bit in (0, 1):
            if i < len(old):
                mat = direct_sum(old[i], site, a, bit)
            else:
                tail = [0, GRID, 0] if bit else [a*GRID, 0, 0]
                tail.extend(a*r[0] for r in site[bit])
                mat = fmpz_mat(len(tail), 1, tail)
            terms.append(mat.transpose() * gram * mat)
        gram = upper(terms[0] + terms[1], (a*GRID)**2)
    assert gram.nrows() == 1
    return Fraction(isqrt(int(gram[0, 0])) + 1, ROOT)


def trajectory(k, a, c, s, tol):
    """Return ct(x_{k+n}), residual bounds, terminal multiplier and error."""
    assert 0 < k < s and 0 < a and 0 < c
    train = []
    old = []
    counts = []
    errors = [Fraction(0)]
    for j in range(1, s+k+1):
        train = advance(train, k, a, c)
        compress(train, tol)
        new = quantize(train)
        scale = c**max(0, j-k)
        err = residual(k, old, new, a, c)
        errors.append(err * scale / a**max(0, k-j))
        if j >= k:
            counts.append(empty(new) * scale)
        if j == s:
            unit = 1 << 45
            nu = Fraction(round(unit * counts[-1] / counts[-2]), unit)
            terminal = residual(k, new, new, a, nu) * nu * scale
        old = new
    return counts, errors, nu, terminal

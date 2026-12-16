"""Check the elimination and resolvent identities of Reverse.tex.

Use the subset transfer and finite-field matrices from transfer.py.
The columns of each map run through the whole monomial basis.
"""

import json
from pathlib import Path

import arrays
from flint import nmod_mat
from transfer import identity, transfer


def variables(k, prime):
    """Multiplication by the individual square-zero variables."""
    n = 1 << k
    for bit in range(k):
        mask = 1 << bit
        x = nmod_mat(n, n, prime)
        for j in range(n):
            if not j & mask:
                x[j | mask, j] = 1
        yield x


def prefixes(x, prime):
    """Return f, g, g' and g'' at each successive prefix sum."""
    one = identity(x[0].nrows(), prime)
    s = 0 * one
    for a in x:
        s += a
        f = one + s + pow(2, -1, prime) * s**2
        inv = f.inv()
        g = inv * (one + s)
        gamma = inv * (one - (one + s) * g)
        derivative = -inv * (g + 2 * (one + s) * gamma)
        yield f, g, gamma, derivative


def check(k, prime, lambdas):
    m = k - 2
    n = 1 << m
    one = identity(n, prime)
    z = list(variables(m, prime))
    x = list(variables(k, prime))
    embedding = nmod_mat(4 * n, n, prime)
    tau, d, sigma, r = (nmod_mat(n, n, prime) for _ in range(4))
    for i in range(n):
        embedding[i << 1, i] = 1
        (d if i & 1 else tau)[i >> 1, i] = 1
        (r if i & (n >> 1) else sigma)[(2 * i) % n, i] = 1

    full = identity(4 * n, prime)
    change = full
    for f, _, _, _ in prefixes(x, prime):
        change = change * f
    matrix = transfer(k, prime)
    u = one
    for _, g, gamma, derivative in prefixes(z, prime):
        u = u + g
    u = u + 2 * g
    j = derivative * tau + gamma * d
    assert j.det()
    # All h free of z_m, checked by the basis of such multipliers.
    for i in range(n >> 1):
        h = shifted = one
        for bit in range(m - 1):
            if i & (1 << bit):
                h = h * z[bit]
                shifted = shifted * z[bit + 1]
        assert j * z[0] * shifted == h * gamma * tau

    for lam in lambdas:
        b = (one - lam * z[0] * sigma).inv() * (lam * sigma - u)
        c = (lam * one - gamma * z[-1] * tau).inv() * gamma * tau
        b1 = lam * (r + z[0] * r * b) - u * c - 2 * gamma
        reduced = lam * b1 - j - z[-1] * j * c
        xy = x[0] * x[-1] * embedding
        lift = embedding + x[0] * embedding * b + x[-1] * embedding * c + xy * b1
        a = lam * full - matrix
        assert a * change * lift == change * xy * reduced
        assert 4 * n - a.rank() == n - reduced.rank()
        if (k, prime, lam) == (4, 79, 24):
            assert not reduced.det()
            continue
        assert a.det() and reduced.det()
        ct = int(reduced.inv()[0, n - 1])
        assert int(a.inv()[0, 4 * n - 1]) == ct
        col = COLUMNS[str(k)]

        def evaluate(name):
            t = pow(lam, -1, prime)
            return sum(c * pow(t, i, prime) for i, c in enumerate(col[name])) % prime

        assert evaluate("Q")
        assert ct * pow(lam, k + 1, prime) * evaluate("Q") % prime == evaluate("P")
    print(f"k={k} p={prime} elimination and kernel checks PASS")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this check with assertions enabled.")
    path = Path(arrays.__file__).with_name("coefficients.json")
    COLUMNS = json.loads(path.read_text())["columns"]
    for width in range(3, 9):
        check(width, 65521, (2, 3, 5, 7, 11, 13))
    check(4, 79, (24,))

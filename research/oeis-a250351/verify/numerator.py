"""Compare the two Newton edges in Numerator.tex with a full transfer."""

from flint import nmod_mat, nmod_poly

from pencil import P, WEIGHTS, operators, transfer


def numerator(weights, prime=P):
    """Use det(I-z(M-e u)), where e is full and u = ct M^(k+1)."""
    k = len(weights)-1
    size = 1 << k
    matrix = transfer(weights, prime)
    row = nmod_mat([[1] + [0]*(size-1)], prime)
    for _ in range(k+1):
        row = row * matrix
    for j in range(size):
        matrix[size-1, j] -= row[0, j]
    return nmod_poly(list(matrix.charpoly())[::-1], prime)


def minor(matrix):
    """Delete the full output and constant input. Retain the unsigned minor."""
    n = matrix.nrows()
    return nmod_mat([[matrix[i, j] for j in range(1, n)]
                     for i in range(n-1)], P).det()


def edges(k, right):
    m = k-2
    n = 1 << m
    h = m-1
    degree = 3*(n-m-1)
    old = 3*(n//2-m)
    a = WEIGHTS[k-1:0:-1]
    # z^k U_k = ct adj(I-zM) e. Only 2n columns contain the last weight.
    rows = []
    for t in range(2*n+1):
        poly = numerator((right,) + WEIGHTS[1:k] + (t,))
        assert poly.degree() == (degree if t else old)
        rows.append([int(poly[i]) for i in range(degree+1)])
    vandermonde = nmod_mat([[pow(i, j, P) for j in range(2*n+1)]
                            for i in range(2*n+1)], P)
    coeffs = vandermonde.inv() * nmod_mat(rows, P)
    assert coeffs[0, 0] == 1 and coeffs[0, old]
    assert coeffs[h, degree-old] and coeffs[degree//3, degree]

    # Compare both edge polynomials with the two smaller adjugates.
    s, delta, op = operators(a)
    _, short_delta, short_op = operators(a[1:])
    hh = nmod_mat([[op[2*i+1, j] for j in range(n//2)]
                   for i in range(n//2)], P)
    normalized = []
    for scale, limit, base, slope in (
        (1, old, short_delta + a[0]*right*short_op, right*hh),
        (2, degree, delta + a[0]*right*s, right*op),
    ):
        edge = [0]*n
        for i in range(degree+1):
            for j in range(2*n+1):
                value = coeffs[j, i]
                if not value:
                    continue
                assert 3*j - scale*i >= -limit
                if 3*j - scale*i == -limit:
                    assert i % 3 == 0
                    edge[j] = int(value)
                    normalized.append((i, j, int(value)*pow(right, -i//3, P) % P))
        poly = nmod_poly(edge, P)
        # Both polynomials have degree < n. One fixed sign must work.
        signs = {1, -1}
        for eta in range(n):
            value = minor(base + eta*slope)
            signs = {sign for sign in signs if poly(eta) == sign*value}
            assert signs
        assert len(signs) == 1
    return normalized


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this check with assertions enabled.")
    for width in range(3, 9):
        length = width-2
        weights = [1, 1] + [0]*(length-1) + [1, 1]
        if length % 2 == 0:
            weights[-3] = 1
        for p in (2, 3):
            u = numerator(weights, p)
            assert u.degree() == 3*((1 << length)-length-1)
            assert u[0] == 1
        print(f"k={width} top coefficient in characteristics 2 and 3 PASS")
    for width in range(4, 8):
        assert edges(width, 1) == edges(width, WEIGHTS[0])
        print(f"k={width} both Newton edges PASS")

"""Binary strip spectra for the asymptotic order bound in OEIS A250351.

Run with Python 3.9 or later. All matrices and polynomials use bit i
for coordinate i. The largest matrix acts on 3**9 coordinates.
"""

from functools import lru_cache
from itertools import permutations, product
from math import lcm

from binaryproof import REL, check, degree, grid, multiply, order, times


# Spectral degrees of the nonzero eigenvalues of the reduced transfers.
DEGREES = {
    2: (1, 2, 3),
    3: (2,),
    4: (3, 10, 26),
    5: (1, 5, 27),
    6: (1, 4, 7, 13, 60, 106, 162),
    7: (6, 9, 33, 52, 59, 60, 214),
    8: (1, 3, 4, 22, 35, 182, 344, 990, 1617),
    9: (2, 53, 409, 1573, 2102),
}
# Bits 0, 1 are the two generators of a slot, bits 2, 3 the next slot.
GAMMA = (0, 6, 7, 9, 10, 13, 15)


def check_multiplier():
    # Direct expansion of f(A) f(B) f(A + B) in the square-zero algebra.
    f_a, f_b, f_ab = {0, 1, 2}, {0, 4, 8}, {0, 1, 2, 4, 8, 5}
    check(multiply(multiply(f_a, f_b), f_ab) == set(GAMMA), "local multiplier")


def gate():
    """Multiply two adjacent slots by Gamma, then differentiate the first."""
    for a, b, mask in product(range(4), range(3), GAMMA):
        if mask & (a + 4*b):
            continue
        i, j = a + mask % 4 - 1, b + mask // 4
        if i >= 0:
            yield a + 4*b, i + 3*j


def repeat(block, stride, digits):
    """Repeat a mask over all choices of the remaining ternary digits."""
    for _ in range(digits):
        block |= (block << stride) | (block << (2*stride))
        stride *= 3
    return block


@lru_cache(maxsize=None)
def expansion(h):
    # Allow four values in the first digit. Shift the higher digits
    # in decreasing order, leaving the first digit itself unchanged.
    rules = []
    for i in reversed(range(1, h)):
        old, new = 3**i, 4*3**(i-1)
        mask = repeat((1 << old) - 1, 3*new, h-i-1)
        rules.append((mask, old, new-old))
    return rules


@lru_cache(maxsize=None)
def layers(h):
    # Before layer i the only four-valued slot is i, afterwards it is i+1.
    layers = []
    for i in range(h-1):
        width = 3**i
        block = repeat((1 << width) - 1, 12*width, h-i-2)
        moves = {}
        for src, dst in gate():
            delta = (dst-src)*width
            moves[delta] = moves.get(delta, 0) ^ (block << (width*src))
        layers.append(tuple(moves.items()))
    return layers


def transfer(h, x):
    for mask, stride, delta in expansion(h):
        x = ((x & mask) | ((x & (mask << stride)) << delta)
             | ((x & (mask << (2*stride))) << (2*delta)))
    for layer in layers(h):
        y = 0
        for delta, mask in layer:
            part = x & mask
            y ^= part << delta if delta >= 0 else part >> -delta
        x = y
    return x >> (3**(h-1))  # Differentiate the last slot.


def characteristic(h):
    """Build cyclic invariant subquotients by binary elimination."""
    basis = {}
    result = 1
    for start in range(3**h):
        if start in basis:
            continue
        x = 1 << start
        pivots = []
        while True:
            row, relation = x, 1 << len(pivots)
            while row and degree(row) in basis:
                u, v = basis[degree(row)]
                row ^= u
                relation ^= v
            if not row:
                result = times(relation, result)
                # The old subspace is zero in the next quotient.
                for i in pivots:
                    basis[i] = basis[i][0], 0
                break
            i = degree(row)
            check(i < 3**h, "coordinate outside the ternary space")
            pivots.append(i)
            basis[i] = row, relation
            x = transfer(h, x)
    check(degree(result) == len(basis) == 3**h, "incomplete cyclic decomposition")
    return result


def divide(a, b):
    check(b != 0, "zero polynomial divisor")
    q = 0
    while a and degree(a) >= degree(b):
        j = degree(a) - degree(b)
        a ^= b << j
        q ^= 1 << j
    return q, a


def gcd(a, b):
    while b:
        a, b = b, divide(a, b)[1]
    return a


def prime_factors(n):
    for p in range(2, n+1):
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        if n == 1:
            break


def roots(f, d):
    """gcd(f, x^(2^d) + x), with repeated squaring modulo f."""
    x = 2
    for _ in range(d):
        x = divide(times(x, x), f)[1]
    return gcd(f, x ^ 2)


def factors(f, degrees):
    """Verify the degrees via the finite-field irreducibility criterion."""
    f >>= order(f)
    # Discard common powers of two in the multiplicities.
    while f > 1:
        root = int(bin(f)[2:][::-2][::-1], 2)  # Keep even exponents.
        if times(root, root) != f:
            break
        f = root
    result = {}
    for d in degrees:
        g = roots(f, d)
        check(degree(g) == d, f"missing factor of degree {d}")
        for p in prime_factors(d):
            check(roots(g, d // p) == 1, f"reducible factor of degree {d}")
        result[d] = g
        while True:
            q, r = divide(f, g)
            if r:
                break
            f = q
    check(f == 1, "unaccounted spectral factor")
    return result


def check_spectra():
    for h, degrees in DEGREES.items():
        actual = factors(characteristic(h), degrees)
        if h <= 5:
            check(actual == factors(REL[h], degrees), f"orbit spectrum at height {h}")
        print(f"Verified the spectrum at height {h}.", flush=True)

    # If a quotient has degree c, each of a, b, c divides the lcm of the other two.
    possible = []
    c = 26*27
    for h in range(3, 10):
        for a, b in product(DEGREES[h], DEGREES[h-1]):
            if lcm(a, b) == lcm(a, c) == lcm(b, c):
                possible.append((h, a, b))
    check(possible == [(5, 27, 26)], "a second possible pole of degree 702")


def check_pole():
    left = factors(REL[5], DEGREES[5])
    right = factors(REL[4], DEGREES[4])
    p, q = times(left[1], left[5]), times(right[3], right[10])
    for h, fs, mult in ((5, left, 4), (4, right, 2)):
        f = 1
        for factor in fs.values():
            for _ in range(mult):
                f = times(f, factor)
        check(REL[h] == f << order(REL[h]), f"multiplicities at height {h}")
    check((p, q) == (0x59, 0x3979), "projections")
    g = grid(5)
    for i, j in product((33, 34), (4, 6)):
        v = sum(g(i+4*a, j+4*b) for a in range(degree(p)+1) if p >> a & 1
                for b in range(degree(q)+1) if q >> b & 1)
        check(v % 2 == 1, f"vanishing projection at ({i},{j})")


def check_determinants():
    for odd in (False, True):
        terms = set()
        zeros = {-2, -1, 1}
        if odd:
            zeros.add(-3)
        for sigma in permutations(range(7)):
            term = tuple(sorted(2+i-sigma[i] for i in range(7)))
            if not zeros.intersection(term) and term.count(4) + term.count(5) >= 5-int(odd):
                terms.symmetric_difference_update((term,))
        leading = (-4, 0, 0, 4, 4, 5, 5) if odd else (-3, -3, 4, 4, 4, 4, 4)
        check(terms == {leading}, "leading term of the strip determinant")


def check_seven():
    check_multiplier()
    check_spectra()
    check_pole()
    check_determinants()
    print("All identities for the asymptotic lower bound passed.")


if __name__ == "__main__":
    check_seven()

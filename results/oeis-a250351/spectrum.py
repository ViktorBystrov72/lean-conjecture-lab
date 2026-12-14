"""Binary strip spectra for the asymptotic order bound in OEIS A250351.

Run with Python 3.9 or later. All matrices and polynomials use bit i
for coordinate i. The default checks seven blocks (heights through 9).
Pass --eight for all eight blocks (heights through 11).
"""

from argparse import ArgumentParser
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
    10: (2, 7, 19, 23, 39, 46, 79, 242, 2865, 2930, 22412),
    11: (1, 2, 3, 4, 5, 52, 298, 314, 694, 2080, 10174, 24827),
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


def reverse(h, i):
    """Reflect a string of h ternary digits."""
    j = 0
    for _ in range(h):
        i, digit = divmod(i, 3)
        j = 3*j + digit
    return j


def projection(indices):
    """Select the given coordinates in increasing order, closing all gaps."""
    mask = sum(1 << i for i in indices)
    # Bit i moves to i - gap, processing the low bits of the gap first.
    # After each step positions stay strictly increasing.
    moves = []
    shift = 1
    while shift <= indices[-1] - len(indices) + 1:
        selected = sum(1 << i for j, i in enumerate(indices) if (i-j) & shift)
        moves.append((selected, shift))
        indices = [i - ((i-j) & shift) for j, i in enumerate(indices)]
        shift *= 2

    def pack(x):
        x &= mask
        for selected, shift in moves:
            part = x & selected
            x = (x ^ part) | (part >> shift)
        return x

    return pack


def cyclic(size, initial, advance, pack):
    """Multiply characteristic polynomials of successive cyclic quotients."""
    basis = [0] * size
    result = 1
    for j in range(size):
        if basis[j]:
            continue
        x = initial(j)
        pivots = []
        while True:
            row, relation = pack(x), 1 << len(pivots)
            while row:
                i = row.bit_length()-1
                pair = basis[i]
                if not pair:
                    break
                row ^= pair[0]
                relation ^= pair[1]
            if not row:
                result = times(relation, result)
                # The old subspace becomes zero in the next quotient.
                for i in pivots:
                    basis[i] = basis[i][0], 0
                break
            pivots.append(i)
            basis[i] = row, relation
            x = advance(x)
    check(all(basis), "incomplete cyclic decomposition")
    check(degree(result) == size, "wrong characteristic degree")
    return result


def characteristic(h):
    """Use the image and kernel of 1 + reflection in characteristic two."""
    pairs, fixed = [], []
    for i in range(3**h):
        j = reverse(h, i)
        if i > j:
            pairs.append((i, j))
        elif i == j:
            fixed.append(i)
    check(2*len(pairs)+len(fixed) == 3**h, "reflection orbits")

    # The quotient ker(1 + R)/im(1 + R) has a basis of palindromes.
    pack = projection(fixed)
    columns = [pack(transfer(h, 1 << j)) for j in fixed]

    def advance(x):
        y = 0
        while x:
            bit = x & -x
            y ^= columns[degree(bit)]
            x ^= bit
        return y

    middle = cyclic(len(fixed), lambda j: 1 << j, advance, lambda x: x)

    # A pair sum is determined by its coefficient at the larger index.
    def initial(j):
        a, b = pairs[j]
        return (1 << a) | (1 << b)

    outer = cyclic(len(pairs), initial, lambda x: transfer(h, x),
                   projection([i for i, _ in pairs]))
    return times(middle, times(outer, outer))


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


def frobenius(f, exponents):
    """Compute x^(2^i) mod f at the requested indices by binary squaring."""
    n = degree(f)
    # Bits below half never need reduction. Spread them to even positions.
    half = (n + 1) // 2
    low = (1 << half) - 1
    spread = []
    width = 1 << (half - 1).bit_length()
    ones = (1 << (2*width)) - 1
    while width > 1:
        width //= 2
        spread.append((width, ones // ((1 << width) + 1)))

    # For the remaining bits tabulate x^(2*i) mod f in groups of four.
    power = divide(1 << (2*half), f)[1]

    def table():
        nonlocal power
        values = [0]
        for _ in range(4):
            values += [p ^ power for p in values]
            power = divide(power << 2, f)[1]
        return values

    upper = [(table(), table()) for _ in range((n - half + 7) // 8)]
    x = divide(2, f)[1]
    result = {}
    for i in range(1, max(exponents)+1):
        a = x & low
        for shift, mask in spread:
            a = (a | (a << shift)) & mask
        for u, (b, c) in zip((x >> half).to_bytes(len(upper), "little"), upper):
            a ^= b[u & 15]
            a ^= c[u >> 4]
        x = a
        if i in exponents:
            result[i] = x
    return result


def factors(f, degrees):
    """Verify the degrees via the finite-field irreducibility criterion."""
    f >>= order(f)
    # Discard common powers of two in the multiplicities.
    while f > 1:
        root = int(bin(f)[2:][::-2][::-1], 2)  # Keep even exponents.
        if times(root, root) != f:
            break
        f = root
    tests = set(degrees)
    for d in degrees:
        tests.update(d // p for p in prime_factors(d))
    powers = frobenius(f, tests)
    result = {}
    for d in degrees:
        g = gcd(f, powers[d] ^ 2)
        check(degree(g) == d, f"missing factor of degree {d}")
        for p in prime_factors(d):
            check(gcd(g, powers[d // p] ^ 2) == 1, f"reducible factor of degree {d}")
        result[d] = g
        while True:
            q, r = divide(f, g)
            if r:
                break
            f = q
    check(f == 1, "unaccounted spectral factor")
    return result


def check_spectra(height):
    for h in range(2, height+1):
        degrees = DEGREES[h]
        actual = factors(characteristic(h), degrees)
        if h <= 5:
            check(actual == factors(REL[h], degrees), f"orbit spectrum at height {h}")
        print(f"Verified the spectrum at height {h}.", flush=True)

    # If a quotient has degree c, each of a, b, c divides the lcm of the other two.
    possible = []
    c = 26*27
    for h in range(3, height+1):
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
    # Seven blocks only require spectra up to height 9.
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

    # With eight blocks the term with seven marked factors is unique.
    terms = []
    for sigma in permutations(range(8)):
        term = tuple(sorted(3+i-sigma[i] for i in range(8)))
        if term.count(4) + term.count(5) >= 7:
            terms.append(term)
    check(terms == [(-4,) + (4,)*7], "leading term for eight blocks")


def check_strips(eight=False):
    check_multiplier()
    check_pole()
    check_determinants()
    check_spectra(11 if eight else 9)
    print(f"Verified the lower bound with {8 if eight else 7} blocks.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--eight", action="store_true",
                        help="check the full bound, including heights 10 and 11")
    check_strips(parser.parse_args().eight)

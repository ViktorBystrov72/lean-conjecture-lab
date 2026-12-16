"""Certify Galois groups for the ordinary columns. See Galois.tex.

A transfer modulo a product of small primes supplies 2*d coefficients.
At each prime verify a proposed reduced fraction, then use square-free
factorizations to certify the symmetric group. No stored counts are needed.
"""

import argparse
from math import comb, isqrt, prod

import numpy as np
from flint import nmod_poly

from arrays import Transfer


# Primes for the denominator and numerator respectively. The two lists
# may differ, for instance if just one polynomial has repeated factors.
PRIMES = {
    3: ((101, 103, 107), ()),
    4: ((101, 103, 107), ()),
    5: ((101, 103, 113), (103, 107)),
    6: ((101, 107, 113), (101, 107)),
    7: ((101, 103, 107), (101, 103, 107)),
    8: ((107, 113, 131), (101, 103, 131)),
    9: ((109, 137, 139), (101, 107, 139)),
    10: ((101, 107), (103, 109, 113, 127)),
    11: ((103, 107), (101, 103, 107)),
    12: ((101, 113), (131, 149)),
    13: ((101, 103, 107, 113), (107, 113, 127)),
    14: ((101, 107, 149), (101, 103, 107, 109)),
    15: ((101, 103, 113), (107, 139)),
    16: ((103, 107, 109), (101, 103, 113)),
}


def terms(k, modulus, length):
    """Evaluate the subset transfer in the square-zero algebra."""
    assert (2+2*(k-1)+comb(k-1, 2)) * (modulus-1) < 2**64
    v = np.zeros(1 << k, dtype=np.uint64)
    v[-1] = 1
    work = np.empty_like(v)
    for i in range(k + length):
        if i >= k:
            yield int(v[0])
        b = v[1::2]
        low, high = work.reshape(2, -1)
        np.add(b, v[::2], out=high)
        low[:] = high
        for j in range(k-1):
            shape = (-1, 2, 1 << j)
            x, y, z = low.reshape(shape), high.reshape(shape), b.reshape(shape)
            x[:, 1] += y[:, 0]
            y[:, 1] += z[:, 0]
        work %= modulus
        v, work = work, v


def propose(data, d, p):
    """Berlekamp--Massey only proposes a denominator."""
    assert (d+1)*p*p < 2**63
    a = np.array(data[::-1], dtype=np.int64)
    q, old = np.zeros((2, d+1), dtype=np.int64)
    q[0] = old[0] = 1
    size = previous = 0
    last, scale = -1, 1
    for i in range(2*d):
        start = 2*d-1-i
        error = int(q[:size+1] @ a[start:start+size+1]) % p
        if not error:
            continue
        if 2*size <= i:
            saved = q.copy()
        offset = i-last
        assert offset+previous <= d
        block = q[offset:offset+previous+1]
        block -= (error*scale % p) * old[:previous+1]
        block %= p
        if 2*size <= i:
            previous, size = size, i+1-size
            old, last, scale = saved, i, pow(error, -1, p)
    return nmod_poly(q.tolist(), p)


def fraction(k, data, p, *, allow_drop=False):
    d = 3 << (k-2)
    values = [x % p for x in data]
    q = propose(values, d, p)
    if allow_drop and q.degree() < d:
        return None
    # Agreement in 2*d coefficients forces equality with the true fraction
    # by cross multiplication. Coprimality and degree d force no cancellation.
    numerator = (q * nmod_poly(values, p)).truncate(2*d)
    assert q[0] == numerator[0] == 1 and q.degree() == d
    assert numerator.degree() == d-3*(k-1) and q.gcd(numerator).degree() == 0
    if k == 4:
        assert numerator == nmod_poly([1, 0, 0, 1], p)
    return q, numerator


def cycles(f):
    """Read the cycle type of Frobenius from the FLINT factorization."""
    assert f.gcd(f.derivative()).degree() == 0
    unit, factors = f.factor()
    assert all(e == 1 for _, e in factors)
    assert f == prod((g for g, _ in factors), start=int(unit))
    return sorted(g.degree() for g, _ in factors)


def prime(n):
    return n > 1 and all(n % j for j in range(2, isqrt(n)+1))


def sums(lengths):
    """The coefficient support of product(1 + x^l), encoded as bits."""
    mask = 1
    for length in lengths:
        mask |= mask << length
    return mask


def compatible(n, b, lengths):
    """Each cycle must fit into some orbit of blocks of size b."""
    for i, length in enumerate(lengths):
        for r in range((length+b-1)//b, min(n//b, length)+1):
            if length % r:
                continue
            others = (x//r for j, x in enumerate(lengths) if j != i and not x % r)
            if (sums(others) >> (b-length//r)) & 1:
                break
        else:
            return False
    return True


def symmetric(n, types):
    assert n >= 6 and all(sum(c) == n for c in types)
    degrees = (1 << (n//2+1))-2
    blocks = {b for b in range(2, n//2+1) if n % b == 0}
    odd = isolated = False
    for c in types:
        degrees &= sums(c)
        blocks = {b for b in blocks if compatible(n, b, c)}
        odd |= (n-len(c)) % 2 == 1
        isolated |= any(prime(l) and l <= n-3 and sum(x % l == 0 for x in c) == 1
                        for l in c)
    assert degrees == 0 and not blocks and isolated and odd


def certify(k):
    d = 3 << (k-2)
    den, num = PRIMES[k]
    primes = sorted(set(den + num))
    assert all(map(prime, primes))
    modulus = prod(primes)
    data = list(terms(k, modulus, 2*d))
    if k <= 8:
        assert data == [v % modulus for v in Transfer(k).terms(2*d)]
    qtypes, ptypes = [], []
    for p in primes:
        q, numerator = fraction(k, data, p)
        if p in den:
            qtypes.append(cycles(q))
            print(f"k={k} prime={p} denominator", *qtypes[-1], flush=True)
        if p in num:
            ptypes.append(cycles(numerator))
            print(f"k={k} prime={p} numerator", *ptypes[-1], flush=True)
    # The only repeated degree among these groups is shared by Q_4 and U_5.
    # Their two actions at the same prime separate the alternating factors.
    if k == 4:
        assert qtypes[sorted(den).index(103)] == [5, 7]
    if k == 5:
        assert ptypes[sorted(num).index(103)] == [1, 3, 8]
    symmetric(d, qtypes)
    if k >= 5:
        symmetric(d-3*(k-1), ptypes)
    print(f"k={k} PASS", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this check with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=int, nargs="?", default=3)
    parser.add_argument("last", type=int, nargs="?", default=8)
    args = parser.parse_args()
    if not 3 <= args.first <= args.last <= max(PRIMES):
        parser.error(f"expected 3 <= first <= last <= {max(PRIMES)}")
    for width in range(args.first, args.last+1):
        certify(width)

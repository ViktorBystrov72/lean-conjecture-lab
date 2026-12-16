"""Check independence of discriminant square classes in Galois.tex.

One column for Q_3, then Q_k and U_k in that order for 4 <= k <= last.
The reducible U_4 contributes the quadratic field of the cube roots of unity.
Only rows with nonzero discriminants at every width are used.
"""

import argparse
from math import comb, prod

from flint import nmod_poly

from groups import PRIMES, cycles, fraction, prime, terms


def sign(f, p):
    """Frobenius parity, or None if p divides the discriminant."""
    n = f.degree()
    # f has constant term one. The monic reciprocal has the same
    # discriminant and avoids leading-coefficient corrections.
    g = nmod_poly(f.coeffs()[::-1], p)
    assert g.degree() == n and g[n] == 1
    disc = (-1)**(n*(n-1)//2) * int(g.resultant(g.derivative()))
    if disc % p == 0:
        return None
    bit = int(pow(disc, (p-1)//2, p) == p-1)
    if n <= 192:
        assert bit == (n - len(cycles(f))) % 2
    return bit


def batches(last):
    """Run a single transfer for as many primes as fit in one word."""
    bound = 2*last + comb(last-1, 2)
    batch = []
    for p in range(101, 500):
        if prime(p):
            if bound * (prod(batch)*p - 1) >= 2**64:
                yield batch
                batch = []
            batch.append(p)
    if batch:
        yield batch


def rows(last):
    for batch in batches(last):
        values = {p: 0 for p in batch}
        for k in range(3, last+1):
            if not values:
                break
            print(f"k={k} testing", *values, flush=True)
            data = list(terms(k, prod(values), 2*(3 << (k-2))))
            for p in list(values):
                pair = fraction(k, data, p, allow_drop=True)
                if pair is None:
                    del values[p]
                    continue
                for i, f in enumerate(pair[:1] if k == 3 else pair):
                    b = sign(f, p)
                    if b is None:
                        del values[p]
                        break
                    position = 0 if k == 3 else 2*k-7+i
                    values[p] |= b << position
        yield from values.items()


def certify(last):
    size = 2*last-5
    basis = {}
    used = []
    for p, row in rows(last):
        value = row
        while value:
            j = value.bit_length()-1
            assert j < size
            if j not in basis:
                used.append(p)
                basis[j] = value
                print(f"p={p} row={row:#x} rank={len(basis)}", flush=True)
                break
            value ^= basis[j]
        if len(basis) == size:
            break
    assert len(basis) == size
    print("independent rows at", *used)
    print(f"through k={last} rank={size} PASS")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this check with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("last", type=int, nargs="?", default=8)
    args = parser.parse_args()
    if not 4 <= args.last <= max(PRIMES):
        parser.error(f"expected 4 <= last <= {max(PRIMES)}")
    certify(args.last)

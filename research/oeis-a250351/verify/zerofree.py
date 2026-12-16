"""Certify a zero-free disk from a short prefix, without recovering P or Q.

All inequalities use integers or Fractions. NumPy stores unsigned integers
for the two outward-rounded transfer runs. See the finite test in Disk.tex.
"""

import argparse
from fractions import Fraction

import numpy as np


def endpoints(k, steps, upper):
    """Enclose the empty and full entries of M^j e, j=k,...,k+steps."""
    scale = (k + 2) // 2
    # If the largest input is 2^50, all intermediate results fit in 64
    # bits. Each is a nonnegative partial sum of a row of the scaled step.
    row_sum = scale**2 + scale + (k - 1) * (1 + scale) + (k - 1) * (k - 2) // 2
    assert row_sum < (1 << 13)
    state = np.zeros(1 << k, dtype=np.uint64)
    state[-1] = 1
    work = np.empty_like(state)
    shift = 0
    for j in range(1, k + steps + 1):
        # Before rounding, entry I represents
        # scale^(j+k-|I|) (M^j e)_I divided by 2^shift.
        low, high = work.reshape(2, -1)
        outgoing = state[1::2]
        np.multiply(outgoing, scale, out=high)
        high += state[::2]
        np.multiply(high, scale, out=low)
        for bit in range(k - 1):
            shape = (-1, 2, 1 << bit)
            a, b, c = low.reshape(shape), high.reshape(shape), outgoing.reshape(shape)
            a[:, 1] += b[:, 0]
            b[:, 1] += c[:, 0]
        drop = max(0, int(work.max()).bit_length() - 50)
        if drop:
            if upper:
                work += (1 << drop) - 1
            work >>= drop
            shift += drop
        state, work = work, state
        if j >= k:
            yield (Fraction(int(state[0]) << shift, scale ** (j + k)),
                   Fraction(int(state[-1]) << shift, scale**j))


def prefix(k, s):
    """Bound Lambda on both sides and b above using the reflected pairing."""
    lower, full_lo = zip(*endpoints(k, s + 1, False))
    upper, full_hi = zip(*endpoints(k, 2 * s + k, True))
    assert all(0 < x <= y for x, y in zip(lower, upper))
    assert lower[0] <= 1 <= upper[0] and lower[1] <= k + 1 <= upper[1]
    alpha = full_lo[s + 1] / full_hi[s]
    beta = upper[s + 1] / lower[s]
    assert 0 < alpha <= beta
    reciprocal = 2 * alpha**s / upper[s] - upper[2 * s + k] / (alpha**k * lower[s]**2)
    assert reciprocal > 0
    # Lower bounds for coefficients of (1-t) F(t/Lambda), rounded down.
    yield Fraction(1, reciprocal)
    for j in range(1, s + 1):
        yield max(Fraction(0), (lower[j] - beta * upper[j - 1]) / beta**j)


def bound(k, s):
    """Return an upper bound on ||1 - H G||_1 for a polynomial H."""
    coefficients = prefix(k, s)
    mass = next(coefficients)
    unit = 1 << 48
    p = [unit] + [int(unit * x) for x in coefficients]
    missing = unit * mass - sum(p)
    assert missing >= 0
    # Find a short approximate inverse. Only the residual below matters.
    q = [unit]
    for j in range(1, s + 1):
        q.append(-sum(p[i] * q[j - i] for i in range(1, j + 1)) // unit)
    residual = 0
    for j in range(1, 2 * s + 1):
        residual += abs(sum(p[i] * q[j - i] for i in range(max(0, j - s), min(j, s) + 1)))
    return (residual + missing * sum(map(abs, q))) / unit**2


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this check with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=int, nargs="?", default=1)
    parser.add_argument("last", type=int, nargs="?", default=12)
    args = parser.parse_args()
    if not 1 <= args.first <= args.last <= 25:
        parser.error("expected 1 <= first <= last <= 25")
    for width in range(args.first, args.last + 1):
        length = 6 * (width + 1)
        error = bound(width, length)
        assert error < 1, f"no certificate at k={width}"
        print(f"k={width} s={length} residual <= {-(-error * 1000000 // 1)}/1000000", flush=True)

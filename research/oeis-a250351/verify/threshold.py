"""Count zeros in the disk of convergence of a column of OEIS A250351.

The proof in Threshold.tex uses bounds on the transfer, the Perron root
and the total mass. Only the proposals in tensor.py and the choice of a
Laurent polynomial by FFT use floating point.
"""

import argparse
from collections import defaultdict
from fractions import Fraction
from math import ceil, comb, floor, isqrt

import numpy as np
from flint import fmpz_poly

from tensor import trajectory


UNIT = 1 << 52


def dual_bounds(k, a):
    """Sum squares by tracking two assignments of the same subset."""
    counts = {(0, 0): 1}
    yield Fraction(1)
    for _ in range(k):
        after = defaultdict(int)
        for (i, j), weight in counts.items():
            for add in (0, 1):
                # An unused row contributes its squared dual weight.
                w = weight if add else weight * a**2
                for x in range(min(i+add, 2) + 1):
                    for y in range(min(j+add, 2) + 1):
                        after[i+add-x, j+add-y] += w * comb(i+add, x) * comb(j+add, y)
        counts = after
        yield Fraction(isqrt(counts[0, 0] * UNIT**2) + 1, UNIT)


def enclose(k, counts, errors, dual):
    """Propagate the residuals against the reflected exact trajectory."""
    low, high = [], []
    for n, value in enumerate(counts):
        err = sum(errors[i]*dual[k]*high[n-i] for i in range(1, n+1))
        err += sum(errors[i]*dual[n+k-i] for i in range(n+1, n+k+1))
        lo, hi = ceil(value - err), floor(value + err)
        if n <= 1:
            assert lo <= (k+1)**n <= hi
            lo = hi = (k+1)**n
        assert 0 < lo <= hi
        low.append(lo)
        high.append(hi)
    return low, high


def growth(low, high, errors, nu, terminal, bound):
    """Certify lower and upper bounds on Lambda by induction on count ratios."""
    s = len(low) - 1

    def loss(x):
        z = terminal
        for i in range(s, 0, -1):
            z = (z + (x+nu)*errors[i]) / x
        return z * bound

    start = Fraction(low[s], high[s-1])
    alpha = Fraction(floor(UNIT * min(start, nu - 2*loss(nu))), UNIT)
    assert 0 < alpha <= start and alpha + loss(alpha) <= nu
    stop = min(Fraction(high[i], low[i-1]) for i in range(1, s+1))
    beta = Fraction(ceil(UNIT * stop), UNIT)
    assert alpha <= beta
    return alpha, beta


def polynomial(k, low, high, alpha, beta):
    """Lower coefficients for g and an upper bound on the missing mass."""
    s = len(low) - 1
    factor = 2 - (beta/alpha)**(s+k)
    assert factor > 0
    mass = high[s] / (alpha**s * factor)
    p = [UNIT]
    power = Fraction(1)
    for j in range(1, s+1):
        power *= beta
        p.append(max(0, floor(UNIT * (low[j] - beta*high[j-1]) / power)))
    missing = mass - Fraction(sum(p), UNIT)
    assert missing >= 0
    return p, Fraction(ceil(UNIT * missing), UNIT)


def winding(p, missing, n):
    """Use the ordinary (noncyclic) product to verify the FFT proposal."""
    assert len(p) <= n
    values = np.fft.rfft(np.asarray(p, float)/UNIT, n=2*n)
    proposed = np.fft.fftshift(np.fft.irfft(1 / values))
    q = [int(x) for x in np.rint(UNIT * proposed)]
    # q[j] represents the coefficient of degree j-n, in units of 1/UNIT.
    residual = fmpz_poly(p)*fmpz_poly(q) - fmpz_poly([0]*n + [UNIT**2])
    delta = Fraction(sum(abs(int(x)) for x in residual.coeffs()), UNIT**2)
    size = Fraction(sum(map(abs, q)), UNIT)
    test = delta + missing*size
    assert test < 1
    center = Fraction(sum(i*x*q[n-i] for i, x in enumerate(p)), UNIT**2)
    derivative = Fraction(sum(i*abs(x) for i, x in enumerate(p)), UNIT)
    error = abs(center - round(center)) + derivative * size * delta / (1-delta)
    assert error < Fraction(1, 2)
    return round(center), test, error


def locate(p, missing, radius):
    """Rouche on a disk about a rational complex center and its conjugate."""
    x, y = Fraction(978105516, 10**9), Fraction(201029358, 10**9)
    assert 0 < radius < y and x*x + y*y < (1-radius)**2

    def evaluate(coefficients):
        u = v = Fraction(0)
        for value in reversed(coefficients):
            u, v = u*x - v*y + Fraction(value, UNIT), u*y + v*x
        return abs(u), abs(v)

    value = sum(evaluate(p))
    slope = max(evaluate([i*p[i] for i in range(1, len(p))]))
    quadratic = Fraction(sum(comb(i, 2)*abs(v) for i, v in enumerate(p)), UNIT)
    assert radius * slope > value + missing + radius**2 * quadratic


def certify(k):
    w = k + 1
    a, c = (6*w+5)//10, (9*w+5)//10
    # The small isolating disks need a tighter bound than the unit circle.
    s, tol = (8*w, 1e-14) if k == 38 else (7*w, 1e-13)
    counts, errors, nu, terminal = trajectory(k, a, c, s, tol)
    dual = list(dual_bounds(k, a))
    low, high = enclose(k, counts, errors, dual)
    alpha, beta = growth(low, high, errors, nu, terminal, dual[k])
    p, missing = polynomial(k, low, high, alpha, beta)
    count, test, error = winding(p, missing, 32768)
    assert count == (2 if k == 38 else 0)
    if k == 38:
        locate(p, missing, Fraction(1, 10000))
    print(f"k={k} s={s} zeros={count} test <= {ceil(test*1000000)}/1000000 "
          f"winding error <= {ceil(error*1000000)}/1000000", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this check with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=int, nargs="?", default=6)
    parser.add_argument("last", type=int, nargs="?")
    args = parser.parse_args()
    last = args.first if args.last is None else args.last
    if not 1 <= args.first <= last <= 38:
        parser.error("expected 1 <= first <= last <= 38")
    for width in range(args.first, last+1):
        certify(width)

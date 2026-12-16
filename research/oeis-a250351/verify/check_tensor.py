"""Compare the compressed certificate against the full transfer on small inputs."""

from fractions import Fraction
from math import isqrt

from flint import fmpz_mat

from arrays import Transfer
from tensor import GRID, advance, compress, empty, quantize, residual
from threshold import UNIT, dual_bounds, enclose


def entries(k, train, a, scale):
    """Expand the free and forced bits in the original subset coordinates."""
    forced = k - len(train)
    for mask in range(1 << k):
        if (mask+1) % (1 << forced):
            yield Fraction(0)
            continue
        row = fmpz_mat([[1]])
        for i, site in enumerate(train, forced):
            row = row * fmpz_mat(site[(mask >> i) & 1])
        weight = a**(mask.bit_count()-forced)
        yield Fraction(int(row[0, 0]) * scale * weight, GRID**len(train))


def squared(k, a, vector):
    assert len(vector) == 1 << k
    return sum((value / a**mask.bit_count())**2 for mask, value in enumerate(vector))


def check(k):
    a, c = (k+2)//2, k+1
    power = Transfer(k)
    state = [0] * (1 << k)
    state[-1] = 1
    dual = list(dual_bounds(k, a))
    old = train = []
    previous = list(entries(k, old, a, 1))
    assert previous == state
    counts, exact, errors = [], [], [Fraction(0)]
    for j in range(1, 3*k+1):
        state = power.advance(state)
        if j <= k:
            ss = sum((v * a**(k-i.bit_count()))**2 for i, v in enumerate(state))
            assert dual[j] == Fraction(isqrt(ss * UNIT**2) + 1, UNIT)
        train = advance(train, k, a, c)
        compress(train, 1e-13)
        new = quantize(train)
        scale = c**max(0, j-k)
        dense = list(entries(k, new, a, scale))
        step = power.advance(previous)
        eta = residual(k, old, new, a, c) * scale / a**max(0, k-j)
        assert squared(k, a, [x-y for x, y in zip(dense, step, strict=True)]) <= eta**2
        errors.append(eta)
        if j >= k:
            assert dense[0] == empty(new) * scale
            counts.append(dense[0])
            exact.append(state[0])
        old, previous = new, dense
    nu = Fraction(3*k+1, 3)
    diff = [x-nu*y for x, y in zip(power.advance(previous), previous, strict=True)]
    assert squared(k, a, diff) <= (residual(k, old, old, a, nu) * nu * scale)**2
    low, high = enclose(k, counts, errors, dual)
    assert all(l <= x <= h for l, h, x in zip(low, high, exact, strict=True))
    print(f"k={k} dual, residual, terminal and counts PASS")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this check with assertions enabled.")
    for width in range(1, 8):
        check(width)

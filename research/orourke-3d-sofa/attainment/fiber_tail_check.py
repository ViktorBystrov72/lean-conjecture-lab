"""Rational covers and an independent section integral for FIBER_TAIL.md."""

from fractions import Fraction as Q
from math import isqrt


def sqrt_bounds(x):
    scale = 10**10
    s = isqrt(x.numerator * scale**2 // x.denominator)
    assert s*s <= x*scale**2 < (s+1)**2
    return Q(s, scale), Q(s+1, scale)


def certify(L, limit):
    # Pitch in [0,1/L]. Both lengths k,h must be strictly positive.
    a = sqrt_bounds(Q(8))[1]
    assert L*L > 8
    todo = [(Q(0), 1/L)]
    closed, largest = 0, Q(0)
    while todo:
        left, right = todo.pop()
        low = sqrt_bounds(1-right**2)[0]
        high = sqrt_bounds(1-left**2)[1]
        k = a - low*L
        if k <= 0:
            closed += 1
            continue
        if left:
            h = high*(1/left-L)
            bound = (1-left*L)*k*(k+h)/4
            if bound <= limit:
                largest = max(largest, bound)
                closed += 1
                continue
        assert right-left > Q(1, 10**8)
        mid = (left+right)/2
        todo.extend(((left, mid), (mid, right)))
    print(f"L={L}  tail <= {limit}  intervals={closed}  max={float(largest):.9f}")


def allowed_length(a, j, center, w):
    def clip(l, r):
        return max(0, min(r, center+w/2)-max(l, center-w/2))
    return clip(-j-a, min(0, a-j)) + clip(max(0, j-a), j+a)


def direct_slice(a, j, w, e):
    # Integrate (length - e)_+ over window centers by trapezoids,
    # splitting at the zeros of each affine piece as needed.
    ends = [-j-a, min(0, a-j), max(0, j-a), j+a]
    breaks = sorted({x+s*w/2 for x in ends for s in [-1, 1]})
    total = Q(0)
    for l, r in zip(breaks, breaks[1:]):
        u = allowed_length(a, j, l, w)-e
        v = allowed_length(a, j, r, w)-e
        if min(u, v) >= 0:
            total += (r-l)*(u+v)/2
        elif max(u, v) > 0:
            total += (r-l)*max(u, v)**2/(2*abs(u-v))
    return total


def direct(a, w, e):
    # Affine breakpoints for the order of translated endpoints,
    # and for zero values of length - e at those endpoints.
    # In either j range every difference of endpoints is affine
    # with slope -2, -1, 0, 1, or 2. Test rational half-grid data
    # and integrate the resulting piecewise quadratics by Simpson.
    assert all((x*2).denominator == 1 for x in (a, w, e))
    assert 2*a < e < min(4*a, w)
    upper = a+w
    count = int(4*(upper+a))
    vals = [direct_slice(a, -a+Q(i, 8), w, e) for i in range(2*count+1)]
    integral = sum(vals[i]+4*vals[i+1]+vals[i+2] for i in range(0, 2*count, 2))/24
    k, h = 4*a-e, w-e
    assert integral == k*h*(k+h)/4, (a, w, e, integral)


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    for L, limit in [(2830, 172), (2840, 117), (2860, 61),
                     (2880, 33), (2900, 17), (2950, 2)]:
        certify(Q(L, 1000), Q(limit, 10000))
    n = 0
    for a in [Q(1, 2), Q(1), Q(3, 2)]:
        for e in range(int(4*a)+1, int(8*a)):
            for w in range(e+1, 15):
                direct(a, Q(w, 2), Q(e, 2))
                n += 1
    print("Independent rational sliding-window integrals", n)


if __name__ == "__main__":
    main()

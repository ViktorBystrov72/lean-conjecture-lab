"""Exact rational upper bound and Darboux sums for two constant-width rotors."""
from fractions import Fraction as Q
from math import isqrt
import argparse

PRECISION = 2**42
RADIUS = Q(23, 40)


def root(value):
    """Integer floor of PRECISION times the square root of a nonnegative rational."""
    return isqrt((value.numerator * PRECISION**2) // value.denominator)


def atan_interval(x, n):
    """Alternating-series brackets; n must be even and 0 < x < 1."""
    if n % 2 or not 0 < x < 1:
        raise ValueError("invalid arctangent enclosure")
    lo = sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(n))
    return lo, lo+x**(2*n+1)/(2*n+1)


def class_bound():
    # Machin's identity pi/4 = 4 atan(1/5)-atan(1/239).
    a,b = atan_interval(Q(1,5), 12)
    c,d = atan_interval(Q(1,239), 4)
    pi_lo, pi_hi = 16*a-4*d, 16*b-4*c
    x = (pi_lo - 2) / (pi_lo + 2)
    # 4p/(4+p^2) decreases for p > 2.
    result = pi_hi - 2*atan_interval(x, 8)[0] - 4*pi_hi/(4+pi_hi**2)
    assert result < Q(1798583,10**6)
    return result


def partial_roll_bounds():
    pi_lo = Q(333,106)
    pi_hi = Q(355,113)
    def atan_lower(x):
        return x - x**3/3 + x**5/5 - x**7/7
    first = class_bound() + 1 - 2*atan_lower(Q(1,2))
    assert pi_hi/4 + Q(2,3) - atan_lower(Q(2,3)) < Q(7,8)
    # Replace pi by its lower bound in I(r). The smaller critical point of
    # this cubic is between l and u. The other one is greater than 1.
    def polynomial(r):
        return Q(4,3) + 2*r - pi_lo*r*r + 4*r**3/3
    def derivative(r):
        return 2 - 2*pi_lo*r + 4*r*r
    l, u = Q(4435,10000), Q(4437,10000)
    assert derivative(l) > 0 > derivative(u) and derivative(Q(1)) < 0
    assert 8*u < 2*pi_lo  # concave on [l,u]
    imax = polynomial(l) + derivative(l)*(u-l)
    root_lo = Q(5477,10000)
    assert root_lo**2 < Q(3,10)
    second = Q(5,4)*(imax-Q(4,3)) + Q(5,3)*(1-Q(3,10)*root_lo)
    third = 13*imax/12
    assert max(first,second,third) < Q(15,8)
    return first,second,third


def section(t, eps):
    y = (1+t)/2 + eps*(-8*t**4+12*t*t-4)
    factor = Q(1,2) - 8*eps*t**3
    derivative = Q(1,2) - 8*eps*(4*t**3-3*t)
    outer = root(1-y*y)
    notch = root(max(Q(0), RADIUS**2-y*y))
    return factor, derivative, root(1-t*t), outer, notch


def enclose(n, eps):
    if n <= 0 or n % 4:
        raise ValueError("use a positive multiple of four")
    lo, hi = 0, 0
    last = section(Q(-1), eps)
    # Because n is a multiple of four, turning points of sqrt(1-t^2)
    # and of the Jacobian y'(t) are endpoints of partition intervals.
    for i in range(1, n+1):
        now = section(Q(2*i-n,n), eps)
        a,b = sorted((last[0], now[0]))
        c,d = sorted((last[1], now[1]))
        s,S = sorted((last[2], now[2]))
        # y increases, so the outer and notch roots decrease.
        w = 2*(RADIUS*PRECISION+now[3]-last[4]-1)
        W = 2*(RADIUS*PRECISION+last[3]+1-now[4])
        lo += a*c*s*max(0,w)
        hi += b*d*(S+1)*W
        last = now
    # Each transverse width is 2*factor*sqrt(1-t^2); dt=2/n.
    return 4*lo/(n*PRECISION**2), 4*hi/(n*PRECISION**2)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-n", type=int, default=65536)
    n = parser.parse_args().n
    print("class upper bound < 9/5:", class_bound() < Q(9,5))
    for bound in partial_roll_bounds():
        print("partial-roll upper bound <", (bound*10**6).__ceil__(), "/1000000")
    disk = enclose(n, Q(0))
    rotor = enclose(n, -Q(1,200))
    for name, (lo,hi) in (("disk",disk), ("rotor",rotor)):
        # Outward decimal rounding from exact sums.
        print(name, f"{(lo*10**6).__floor__()}/1000000",
              f"{(hi*10**6).__ceil__()}/1000000")
    print("strict improvement for the threefold rotor:", rotor[0] > disk[1])
    if n == 65536:
        assert rotor[0]-disk[1] > Q(726, 10**6)

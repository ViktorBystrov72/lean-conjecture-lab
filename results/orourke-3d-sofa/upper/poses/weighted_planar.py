"""Exact integration bounds for the planar first bend and quarter-strip arc."""

from fractions import Fraction as F
from math import isqrt

S = 10**8
ROOT_TWO = isqrt(2*S*S)
PLANAR_AREA = F(111, 50)
RANK_CUTOFF = F(449, 500)


def up(n, d):
    return -(-n//d)


def band(u):
    """Outward scaled bounds for sqrt(2)-3u/4+u/(2 sqrt(u^2-4))."""
    root = isqrt(u*u-4*S*S)
    lo = ROOT_TWO-up(3*u,4)+u*S//(2*(root+1))
    hi = ROOT_TWO+1-3*u//4+up(u*S,2*root)
    return lo, hi


def width_area_lower(rank):
    """Lower sum for the area cap that comes from the one-line envelope."""
    p = int(rank*S)
    end = 2*ROOT_TWO
    total = 2*p*S
    first = 2*S
    while first < end:
        last = min(first+10000,end)
        total += (last-first)*max(0,min(p,band(last)[0]))
        first = last
    return F(total,S*S)


def critical_height_upper(rank):
    """Upper scaled root of the decreasing band function at this rank."""
    lo, hi = 2*S, 283*S//100
    while lo+1 < hi:
        middle = (lo+hi)//2
        if band(middle)[1]*rank.denominator <= S*rank.numerator:
            hi = middle
        else:
            lo = middle
    return hi


def chord_upper(rank):
    n,d = rank.numerator,rank.denominator
    root = isqrt((d*d-n*n)*S*S)+1
    return up(S+up(root,d),2)


def weighted_upper(subdivisions=4096):
    total = 0
    for i in range(subdivisions):
        p = RANK_CUTOFF*i/subdivisions
        total += critical_height_upper(p)*chord_upper(p)
    return F(total,S*S*subdivisions)*RANK_CUTOFF


if __name__ == "__main__":
    lower = width_area_lower(RANK_CUTOFF)
    upper = weighted_upper()
    assert lower > PLANAR_AREA
    assert upper < F(257,125)
    print("Area at the upper rank cutoff is at least",lower)
    print("Weighted volume is at most",upper)

"""Exact mass bound for a slab with both material transverse coordinates <= 1/sqrt(2)."""

from fractions import Fraction as F
from math import isqrt

from calipers import widest
from overlap import S, angular_data, tail_steps, up

TARGET = F(53, 20)


def band_probability(width, small, both, k_lo, k_hi, error):
    if width <= 0:
        return 0
    large = 7071*(k_lo-error)//10000
    small -= error
    both -= up(14143*error, 10000)
    if min(small, large) <= 0:
        return S
    triangle = max(0, min(small, (both-width)//2))
    norm = k_hi+error
    return min(S, up(S*width, large), S - 2*S*triangle**2//norm**2)


def maximum_mass(events):
    # The final event is the exact diagonal. The rest of this routine covers
    # the independent normal of a slab containing an arbitrary measurable subset.
    c = max(box[0] for box in events[-1][2])
    gamma = isqrt(c*c//2-S*S)+1
    steps = list(tail_steps(events))
    # If the longitudinal component of the normal exceeds 1/2, the mass is <= 2.
    largest = 2*S*S
    denominator = 512
    for j in range(denominator//2):
        p_lo = j*S//denominator
        p_hi = up((j+1)*S, denominator)
        k_lo = isqrt(S*S-p_hi*p_hi)
        k_hi = isqrt(S*S-p_lo*p_lo)+1
        error = up(p_hi*gamma, S)
        # With A >= B >= 0 and A^2+B^2=1-p^2, the minimum B and the
        # minimum sum A+B for A <= 1/sqrt(2) occur at A=1/sqrt(2).
        small = isqrt(S*S//2-p_hi*p_hi)
        both = isqrt(S*S//2)+small
        total = 0
        for u, width, general in steps:
            if u >= 2*c or u*p_lo >= S*S:
                continue
            cap = band_probability(widest(p_lo, p_hi, 6*S-2*u),
                                   small, both, k_lo, k_hi, 0)
            if u >= c:
                cap = min(cap, band_probability(widest(p_lo, p_hi, 2*c-2*u),
                                                small, both, k_lo, k_hi, error))
            total += width*min(general, cap)
        largest = max(largest, total)
    return F(largest, S*S)


if __name__ == "__main__":
    assert 2*F(7071,10000)**2 < 1 and 2 < F(14143,10000)**2
    events = angular_data(int(TARGET*S), roll_den=512, pitch_den=1024, include_diagonal=True)
    bound = maximum_mass(events)
    print(f"Mass in a slab with both transverse cosines <= 1/sqrt(2): {bound}.")
    assert bound < F(64, 25)

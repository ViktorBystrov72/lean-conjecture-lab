"""Exact exclusion of near-diagonal projected unit-slab normals at high volume."""

from fractions import Fraction as F
from math import isqrt

from overlap import S, angular_data, tail_steps, up

TARGET = F(21, 8)
SUBSET = F(261, 100)
RATIO = F(43, 100)
C = F(37, 25)
GAMMA = F(61, 200)


def probability(width, k_lo, k_hi, error, coefficients):
    """An affine coordinate is k times a near-bisector, with perturbation <= error.

    Values, the gradient coefficients and the returned probability all use S.
    """
    if width <= 0:
        return 0
    small_factor, sum_factor = coefficients
    small = small_factor*k_lo//10000 - error
    large = 7071*(k_lo-error)//10000
    both = (sum_factor*k_lo - 14143*error)//10000
    if small <= 0 or large <= 0:
        return S
    triangle = max(0, min(small, (both-width)//2))
    norm = k_hi+error
    return min(S, up(width*S, large), S - 2*triangle**2*S//norm**2)


def widest(p_lo, p_hi, slope):
    return S + up(max(p_lo*slope, p_hi*slope), S)


def veto(steps, critical_length, subset_threshold=SUBSET, coefficients=(4472, 13416)):
    threshold = int(subset_threshold*S)
    c = min(int(C*S), critical_length)
    gamma = min(int(GAMMA*S), isqrt(c*c//2 - S*S)+1)
    denominator = 512
    maximum = 0
    for j in range(up(denominator*S, threshold)):
        p_lo = j*S//denominator
        p_hi = min(up((j+1)*S, denominator), up(S*S, threshold))
        k_lo = isqrt(S*S-p_hi*p_hi)
        k_hi = isqrt(S*S-p_lo*p_lo)+1
        error = up(p_hi*gamma, S)
        integral = 0
        for u, width, general in steps:
            # The material longitudinal span is at most the diameter, <6.
            bound = probability(widest(p_lo, p_hi, 6*S-2*u), k_lo, k_hi, 0, coefficients)
            if u >= c:
                bound = min(bound, probability(
                    widest(p_lo, p_hi, 2*c-2*u), k_lo, k_hi, error, coefficients))
            if u >= 2*c:
                bound = 0
            integral += width*min(bound, general)
        maximum = max(maximum, integral)
    return F(maximum, S*S)


if __name__ == "__main__":
    # The critical two-tube chord bound (POSES §2) decreases for r <= 1.
    assert 16*(2+RATIO**2)**2*(1-RATIO/3)**2 < TARGET**4*(1+RATIO**2)
    assert 2+RATIO**2 < C**2 and RATIO**2 < 2*GAMMA**2
    assert 5*F(4472, 10000)**2 < 1 and 5*F(13416, 10000)**2 < 9
    assert 2*F(7071, 10000)**2 < 1 and 2 < F(14143, 10000)**2
    events = angular_data(int(TARGET*S), roll_den=256, pitch_den=512,
                          include_diagonal=True)
    critical_length = max(box[0] for box in events[-1][2])
    result = veto(list(tail_steps(events)), critical_length)
    print(f"Diagonal interval length <= {critical_length}/{S}.")
    print(f"Conditional volume with a near-diagonal caliper <= {result}.")
    print(f"Whole-body threshold {TARGET}; slab-subset threshold {SUBSET}.")
    assert result < SUBSET

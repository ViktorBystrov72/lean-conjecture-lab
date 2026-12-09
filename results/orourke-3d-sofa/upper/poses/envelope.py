"""Exact upper envelope of the longitudinal section tails at rational angles.

All lengths in the tail calculation use a fixed-point outer enclosure. The
interval operations which filter pitch use rational arithmetic throughout.
"""

from fractions import Fraction as F
from math import isqrt

TARGET = F(539, 200)
LENGTH = 10**5
SQRT = 10**6
PROB = 10**7
PITCH_DEN = 512
STEP = LENGTH // 1000


def ceil(x):
    return -(-x.numerator // x.denominator)


def root_lower(x):
    return F(isqrt((x.numerator * SQRT**2) // x.denominator), SQRT)


def root_upper(x):
    return root_lower(x) + F(1, SQRT)


def arm_upper(component_lo, component_hi, p_lo, p_hi):
    # Squared upper bound equals (1 - n/(3m))/(m * hypot(component,p)),
    # where m=max(component,p), n=min(component,p).
    m_lo = max(component_lo, p_lo)
    m_hi = max(component_hi, p_hi)
    n_lo = min(component_lo, p_lo)
    hyp_lo = root_lower(component_lo**2 + p_lo**2)
    return root_upper((1 - n_lo/(3*m_hi)) / (m_lo*hyp_lo))


def angle_bounds(t, pitch_bins):
    sine = 2*t/(1+t*t)
    cosine = (1-t*t)/(1+t*t)
    if not 0 < sine < cosine:
        raise ArithmeticError("angle must be strictly between zero and 45 degrees")
    max_scale = 0
    for lo, hi, k_lo, k_hi in pitch_bins:
        x_cap = arm_upper(sine*k_lo, sine*k_hi, lo, hi)
        y_cap = arm_upper(cosine*k_lo, cosine*k_hi, lo, hi)
        if x_cap + y_cap >= TARGET:
            max_scale = max(max_scale, 1/k_lo)
    if not max_scale:
        raise ArithmeticError("no pitch can have volume above target")
    return (ceil(LENGTH*max_scale/sine),
            ceil(LENGTH*max_scale/cosine), sine*cosine)


def concentration(h):
    # Maximum fraction of a uniform square in one strip of relative width h.
    if h <= 0:
        return 0
    if h >= 1:
        return PROB
    if 2*h*h <= 1:
        cap = F(1414214, 1000000)*h-h*h/2
    else:
        cap = (1+h*h)/2
    return min(PROB, ceil(PROB*cap))


def main():
    assert F(1414214, 1000000)**2 > 2
    pitch_bins = []
    for i in range(ceil(PITCH_DEN/TARGET)):
        lo = F(i, PITCH_DEN)
        hi = min(F(i+1, PITCH_DEN), 1/TARGET)
        pitch_bins.append((lo, hi, root_lower(1-hi*hi), root_upper(1-lo*lo)))
    events = [angle_bounds(F(i, 256), pitch_bins) for i in range(40, 107)]

    # If the fiber has length >u and u >= cutoff, a j interval crosses
    # the gap between the two i intervals whenever that gap is positive.
    profiles = []
    for a, b, sc in events:
        cuts = sorted((max(a, min(a, x)+min(b, y)), x+y) for x, y, _ in events)
        profiles.append((a+b, sc, cuts))
    top = min(a+b for a, b, _ in events)
    integral = 0
    informative = 0
    for u in range(0, top, STEP):
        upper = PROB
        if 2*u >= top:  # earlier levels safely use the bound one
            for total, sc, cuts in profiles:
                eligible = [other for cutoff, other in cuts if cutoff <= u]
                if eligible:
                    width = total + min(eligible) - 2*u
                    upper = min(upper, concentration(F(width, LENGTH)*sc))
        informative += upper < PROB
        integral += min(STEP, top-u)*upper
    bound = F(integral, LENGTH*PROB)
    print(f"{len(events)} angles, {len(pitch_bins)} pitch bins, "
          f"{informative} nontrivial tail bounds.")
    print(f"Conditional volume at most {bound}; threshold {TARGET}.")
    assert bound < TARGET


if __name__ == "__main__":
    main()

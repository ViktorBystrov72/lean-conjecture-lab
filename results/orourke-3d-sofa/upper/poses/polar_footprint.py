"""Rational volume enclosure coupling footprint and long lines at a polar pose."""

from argparse import ArgumentParser
from fractions import Fraction as F

from bridge_end_envelopes import square_ceil, square_floor
from layer_window_overlap import grid, up


KAPPA = F(987, 1000)
LONGITUDINAL_SPAN = F(567, 100)
END_LENGTH = F(2161, 1000)
SQRT_TWO_HI = F(1414213563, 10**9)
DIAMOND_LO = F(707106781, 10**9)
DIAMOND_HI = F(707106782, 10**9)
CUTOFF = F(28, 25)


def centered_area(u, budget, tilt):
    depth = DIAMOND_LO - F(1, 2) - (budget - u) * DIAMOND_HI * tilt
    return 1 - 4 * depth**2


def strip_area(t, budget, tilt, root_scale):
    u = 2 * t / KAPPA
    half_side = F(1, 2) + (budget - u) * tilt
    radius_squared = half_side**2 + (DIAMOND_HI - half_side)**2
    radius = square_ceil(radius_squared, root_scale)
    root = square_floor(t*t - 1, root_scale)
    width = (SQRT_TWO_HI - 3*t/2 + t/(2*root)) / KAPPA
    width = max(0, min(width, 2*radius))
    strip = (2*radius*width - width**3/(12*radius)
             - width**5/(320*radius**3) - width**7/(3584*radius**5))
    return min(centered_area(u, budget, tilt), strip)


def prove(alternate, extended_tilt=False):
    if extended_tilt:
        tilt, inclination, shift_limit, target = F(29,1000), F(999579,10**6), F(137,1000), F(2329,1000)
    else:
        tilt, inclination, shift_limit, target = F(23,1000), F(999735,10**6), F(7,50), F(23,10)
    baseline = 1 / inclination
    drift = LONGITUDINAL_SPAN/2 + DIAMOND_HI*tilt/(1 + inclination)
    budget = drift + baseline/2
    split = 2 * CUTOFF / KAPPA
    end = 2 * SQRT_TWO_HI / KAPPA
    low_span = split - baseline
    high_span = end - baseline
    weight = baseline / (baseline + 2*low_span)

    assert inclination**2 < 1 - tilt**2
    assert DIAMOND_LO**2 < F(1, 2) < DIAMOND_HI**2
    assert 1 < CUTOFF and CUTOFF**2 < 2 < SQRT_TWO_HI**2
    assert baseline < split < end < budget
    assert end*tilt < 1
    assert high_span < 2*drift
    assert F(1, 2) + budget*tilt < DIAMOND_LO
    assert DIAMOND_LO - F(1, 2) - (budget - baseline)*tilt > shift_limit
    assert DIAMOND_HI - F(1, 2) + shift_limit < DIAMOND_LO/2
    assert (DIAMOND_LO/2)**2 - 2*(DIAMOND_HI - F(1, 2))**2 > 2*shift_limit**2
    baseline_depth = DIAMOND_LO - F(1, 2) - budget*DIAMOND_HI*tilt
    assert DIAMOND_LO - F(1, 2) - budget*tilt > 0
    assert baseline_depth > 0

    mark = KAPPA*END_LENGTH/2
    gap = F(3999, 1000)*KAPPA - mark
    assert baseline < END_LENGTH and mark > 1 and gap > 0
    assert gap**2*(mark**2 - 1) > mark**2
    two_wings = LONGITUDINAL_SPAN**2*tilt**2*(END_LENGTH - baseline)/(2*inclination)
    corners = baseline*tilt**2*high_span*(2*drift - high_span/2)

    same_shift = 1 - DIAMOND_HI - (1 + weight)*budget*tilt
    opposite_shift = (1 - DIAMOND_HI - 2*weight*(DIAMOND_HI - F(1, 2))
                      - (1 - weight)*budget*SQRT_TWO_HI*tilt)
    assert same_shift > 0 and opposite_shift > 0
    small_shift_excess = (max(0,corners-low_span*same_shift**2)
                          + max(0,two_wings-low_span*opposite_shift**2))
    large_shift_loss = 2*low_span*shift_limit**2 - baseline*(1-weight)*(DIAMOND_HI-F(1,2))**2
    assert large_shift_loss >= 0
    excess = max(small_shift_excess,corners+two_wings-large_shift_loss)

    unavoidable_loss = 2*baseline*(1 - weight)*baseline_depth**2
    middle = (baseline + split)/2
    low = low_span*(centered_area(baseline,budget,tilt) + 4*centered_area(middle,budget,tilt)
                    + centered_area(split,budget,tilt))/6
    bins, root_scale = (14009, 10**11) if alternate else (10000, 10**10)
    area_scale = 10**11
    high = sum(up(strip_area(left,budget,tilt,root_scale),area_scale)*(right-left)
               for left, right in grid(CUTOFF, SQRT_TWO_HI, bins)) / area_scale
    cap = baseline + low + 2*high/KAPPA - unavoidable_loss + excess
    print(f"{bins} strip intervals, passing-volume cap <= {up(cap, 10**7)}/10000000.")
    return cap < target


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--alternate", action="store_true")
    parser.add_argument("--extended-tilt", action="store_true")
    args = parser.parse_args()
    raise SystemExit(0 if prove(args.alternate,args.extended_tilt) else 1)

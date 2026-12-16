"""Integrate the paired section bound with a transverse slab near a bisector."""

import argparse
from fractions import Fraction as F

from overlap import S
from section_spans import inverse_span
from wing_matching import radical


KAPPA = F(987, 1000)
TOP = 286600
GRID = 10**6


def layers(window, error, step):
    for level in range(0, TOP, step):
        u = F(level, S)
        extent = 4 * window
        if u >= window:
            span = inverse_span(level, KAPPA, F(1), 6*S)
            if not span:
                continue
            extent = min(extent, F(span, S)+2*window-u)
        width = min(F(1), max(F(0), (extent-u)/2+2*error))
        if width:
            yield F(min(step, TOP-level), S), width, extent-2*u


def centered_mass(width, a, b):
    if width >= a+b:
        return F(1)
    if width <= abs(a-b):
        return width/max(a,b)
    return 1-(a+b-width)**2/(4*a*b)


def axis_cap(step):
    window = F(14143,10000)
    plateau = F(207107,GRID)
    return sum(weight*(width-max(F(0),width/2-plateau)**2)
               for weight,width,_ in layers(window,F(0),step))


def near_axis_cap(step):
    window, correction = F(14145,10000), F(1,50)
    data = tuple(layers(window,F(1,125),step))

    def cap(p_low, p_high, r_low, r_high, swap):
        normal_scale = radical(1-p_high*p_high)[0]
        a = normal_scale/radical(1+r_high*r_high)[1]-p_high*correction
        b = normal_scale*r_low/radical(1+r_low*r_low)[1]-p_high*correction
        if swap:
            a, b = b, a
        return sum(weight*w*centered_mass(1+max(p_low*delta,p_high*delta),a*w,b)
                   for weight,w,delta in data)

    return max(cap(F(p,100),F(p+1,100),F(r,100),F(r+2,100),swap)
               for p in (0,1) for r in range(80,100,2) for swap in (False,True))


def report(label, cap):
    bound = (cap*GRID).__ceil__()
    if bound >= 2360000:
        raise ArithmeticError(f"{label} cap did not reach 59/25")
    print(f"{label} upper cap {bound}/{GRID}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--alternate", action="store_true", help="use a different height partition")
    args = parser.parse_args()
    report("Axis with a bisector slab", axis_cap(173 if args.alternate else 100))
    report("Near axis with slab ratio at least 4/5", near_axis_cap(317 if args.alternate else 500))

"""Exact checks for joint end volumes at complementary yaw marks."""

import argparse
from fractions import Fraction as F
from math import isqrt

from layer_window_overlap import grid, up
from wing_matching import clip, integral


Q = ((-F(1, 2), -F(1, 2)), (F(1, 2), -F(1, 2)),
     (F(1, 2), F(1, 2)), (-F(1, 2), F(1, 2)))


def lower_envelope_integral(rows):
    """Integral of the positive part of the minimum of affine rows on Q."""
    rows = tuple(dict.fromkeys(rows))
    common = list(Q)
    for row in rows:
        common = clip(common, row)
    result = F(0)
    for row in rows:
        active = common
        for other in rows:
            if other != row:
                active = clip(active, tuple(y - x for x, y in zip(row, other)))
        result += integral(active, row)
    return result


def endpoint_rows(marks, k, height_gradient):
    """Build the two capacity bounds using only span intercept bounds."""
    lower, upper = [], []
    for span, left, right in marks:
        a = tuple(x + y for x, y in zip(left, height_gradient))
        b = tuple(x + y for x, y in zip(right, height_gradient))
        lower.append((-a[0], -a[1], span - 4/k + sum(map(abs, b))/2))
        upper.append((b[0], b[1], span - 4/k + sum(map(abs, a))/2))
    return lower, upper


def check_example():
    marks = ((F(129, 40), (-F(5, 4), F(0)), (F(4, 5), F(0))),
             (F(651, 200), (-F(4, 5), F(0)), (F(5, 4), F(0))))
    lower, upper = endpoint_rows(marks, F(1), (F(0), F(0)))
    capacities = lower_envelope_integral(lower), lower_envelope_integral(upper)
    assert capacities == (F(1, 40), F(759, 25000))
    assert all(lower_envelope_integral([row]) > F(31, 1000) for row in upper)
    print(f"Exact joint end caps {capacities[0]} and {capacities[1]}.")


def square_floor(value, scale):
    return F(isqrt(value.numerator*scale**2//value.denominator), scale)


def square_ceil(value, scale):
    lower = square_floor(value, scale)
    return lower if lower**2 == value else lower + F(1, scale)


def corner_moment(head, a, b):
    """Integral of (head-a*x-b*y)_+ on [0,1]^2."""
    assert a > 0 and b >= 0
    if head <= 0:
        return F(0)
    if not b:
        return (head**2 - max(0, head-a)**2) / (2*a)
    return (head**3 - max(0, head-a)**3 - max(0, head-b)**3
            + max(0, head-a-b)**3) / (6*a*b)


def low_inclination_cap(alternate):
    bins, scale = (1423, 10**9) if alternate else (1024, 10**8)
    k = F(173, 200)
    p = error = F(1, 125)
    a, b = F(40, 37), F(37, 40)
    turn_length = square_ceil(1+b*b, scale) * (1+1/b)
    kappa = square_floor(1-p*p, scale)
    span = (turn_length + (a+b)*(1+error)/2) / kappa
    coefficient_error = (a+b)/2*((1+error+error**2)/kappa-1) + p*(1+error)/kappa
    base = span + (a+b)/2 - 4/k + coefficient_error
    radius = square_ceil(1/(k*k)-1, scale)
    upper = F(0)
    for lo, hi in grid(F(0), F(1), bins):
        horizontal = radius * hi
        vertical = radius * square_ceil(1-lo*lo, scale)
        upper = max(upper, corner_moment(base+vertical, a-horizontal, vertical))
    cap = up(upper)
    print(f"{bins} direction intervals, end volume <= {cap}/1000000.")
    assert cap + 2129999 < 2300000


def check_shared_anchor_displacement():
    k, tilt = F(56, 65), F(33, 65)
    pitch, kappa = F(1500, 15661), F(15589, 15661)
    a, b = F(48, 73), F(55, 73)
    assert k*k + tilt*tilt == pitch*pitch + kappa*kappa == a*a + b*b == 1
    root_lo, root_hi = F(1414213, 10**6), F(1414214, 10**6)
    assert root_lo**2 < 2 < root_hi**2
    u_lo, u_hi = 4*tilt - root_hi*k, 4*tilt - root_lo*k
    width_lo, width_hi = (1-u_hi)/k, (1-u_lo)/k
    rate = kappa*b - pitch*tilt/k
    assert 0 < u_lo < u_hi < 1 and 0 < width_lo < width_hi < 1 and rate > 0

    lower_average = 4*pitch/k + rate*u_lo
    assert lower_average > F(126, 125)
    single = pitch*(4-tilt)/k + kappa*b
    assert F(995, 1000) < single - kappa*a*width_hi <= single - kappa*a*width_lo < F(996, 1000)

    error = F(1, 1000)
    perturbed = 4*pitch/k + rate*(u_lo-root_hi*k*error) - error
    assert perturbed > F(503, 500)
    print("Joint anchor slab difference above 1.008, above 1.006 with row errors 0.001.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--alternate", action="store_true")
    args = parser.parse_args()
    check_example()
    low_inclination_cap(args.alternate)
    check_shared_anchor_displacement()

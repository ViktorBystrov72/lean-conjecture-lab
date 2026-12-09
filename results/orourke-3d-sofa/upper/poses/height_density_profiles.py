"""Apply the nonlinear station certificate to the polar drift and end bands."""

from argparse import ArgumentParser
from fractions import Fraction as F

from bridge_end_envelopes import corner_moment, square_ceil, square_floor
from layer_window_polygons import SQUARE, polygon_area
from thickened_sections import MIN_BRIDGE_K, drift_cover, polar_area, prove_intercept
from wing_matching import clip


def check_tilted_deficit():
    gap, k, shrink = F(299,100), F(399,401), F(11,20)
    drift_x, drift_z = gap*12/399, gap*16/399
    radius = F(707,1000)/(1+(1-k)/2)
    inner = [((1-shrink)*x, (1-shrink)*z) for x, z in SQUARE]
    for a in (1,-1):
        for b in (1,-1):
            inner = clip(inner, (-a,-b,(1-shrink)*radius-a*drift_x-b*drift_z))
    upper = polar_area(k)
    disk = F(22,7)/64
    deficits = 2*upper-F(8,5)+disk
    reduced_radius = radius-F(1,100)/shrink
    assert F(1,2)<reduced_radius<1
    midpoint = shrink**2*(1-2*(1-reduced_radius)**2)
    assert polygon_area(inner)>F(126,1000)>F(111,1000)>deficits
    assert midpoint>F(6,25)
    assert polygon_area(inner)-disk>F(19,250)
    assert 2*upper<F(1661,1000) and upper<F(831,1000)
    print("Tilted short-gap midpoint deficit is greater than 6/25.")


def mean_positive_square(center, amplitude):
    if center <= -amplitude:
        return F(0)
    if center >= amplitude:
        return center**2 + amplitude**2/3
    return (center+amplitude)**3/(6*amplitude)


def check_placed_bridge():
    k, dx, dz = F(399,401), F(24,401), F(32,401)
    assert dx**2+dz**2+k**2 == 1
    root_lo = square_floor(F(1,2),10**10)
    root_hi = square_ceil(F(1,2),10**10)
    sxx, sxz, szz = 1-dx**2/(1+k), -dx*dz/(1+k), 1-dz**2/(1+k)
    shift = F(1,1000)
    removed = F(0)
    for sign in (1,-1):
        a, b = sxx+sign*sxz, szz+sign*sxz
        drift = abs(dx+sign*dz)
        assert a > 0 and b > 0
        offset = a*F(3,20)
        error = (a+b+drift)*shift
        for side in (1,-1):
            h = (a+b)/2+side*offset
            lo, hi = h-root_hi-error, h-root_lo+error
            removed += max(0, mean_positive_square(lo,drift)
                           - mean_positive_square(hi-a/2,drift)
                           - mean_positive_square(hi-b/2,drift)
                           + mean_positive_square(lo-(a+b)/2,drift))/(a*b)
    offset = dz*(F(3,20)-shift)-dx*shift
    assert offset > 0 and offset**2 > (dx**2+dz**2)/100
    clear = F(1131,1000)*(polar_area(k)-F(7,500))+F(3,4)*(2-removed)
    headroom = (F(19,5)+shift)/2-(2-shift)/k
    width_v = (dx+dz)*root_hi/k
    widths_u = (1-(dz-dx)*root_lo/k, 1+(dz-dx)*root_hi/k)
    ends = sum(corner_moment(headroom+(width_u+width_v)/2,width_u,width_v)
               for width_u in widths_u)
    assert clear < F(2099,1000) and ends < F(155,1000)
    assert clear+ends < F(2254,1000)
    print("The placed polar-bridge neighborhood has whole-body volume below 2254/1000.")


def prove(alternate, wall_switch):
    if wall_switch:
        check_placed_bridge()
    else:
        check_tilted_deficit()
    size = 32
    cap = F(2631, 1000) if wall_switch else F(66, 25)
    # The nonlinear proof takes each source from an outer quarter. A station
    # in the middle half therefore pays at least 3/4 of its own area deficit.
    weights = [F(0)]*(size//4) + [F(3, 4)]*(size//4)
    root_scale = 10**11 if alternate else 10**10
    all_k = (MIN_BRIDGE_K, F(9, 10), F(49, 50), F(1)) if alternate else (MIN_BRIDGE_K, F(1))
    high_k = (F(37, 40), F(49, 50), F(1)) if alternate else (F(37, 40), F(1))
    earlier = (
        (F(0), F(277, 125), F(547, 250), F(79, 25)),
        (F(1, 1000), F(2227, 1000), F(2197, 1000), F(157, 50)),
    )
    improved = (
        (F(0), F(2208, 1000), F(2181, 1000), F(317, 100)),
        (F(1, 1000), F(2220, 1000), F(2190, 1000), F(63, 20)),
    )
    trials = improved if wall_switch else earlier
    for shortening, all_limit, high_limit, intercept in trials:
        drift_cover(size, weights, cap, shortening, all_limit, all_k, root_scale)
        drift_cover(size, weights, cap, shortening, high_limit, high_k, root_scale)
        prove_intercept(size, weights, cap, alternate, intercept, shortening)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--alternate", action="store_true")
    parser.add_argument("--wall-switch", action="store_true")
    args = parser.parse_args()
    prove(args.alternate, args.wall_switch)

"""Certify the chord ellipsoid by eliminating the yaw angle."""

from argparse import ArgumentParser
from fractions import Fraction as F
from math import isqrt


MIN_DIAMETER = F(3999, 1000)
ROOT_SCALE = 10**12
STANDARD = (MIN_DIAMETER, F(3, 16), F(1, 8), F(93745, 100000))
LONG = (F(49, 10), F(1, 4), F(19, 100), F(951, 1000))


def sqrt_upper(value):
    floor = isqrt(value.numerator * ROOT_SCALE**2 // value.denominator)
    return F(floor + 1, ROOT_SCALE)


def threshold_upper(axial, radial):
    squared = axial**2 + radial**2
    return (axial + radial * sqrt_upper(squared - 1)) / squared


def certify(partitions, specification=STANDARD):
    diameter, axial_ratio, radial_ratio, limit = specification
    axial_radius, radial_radius = axial_ratio*diameter, radial_ratio*diameter
    peak = F(0)
    for index in range(partitions):
        lower, upper = F(index, partitions), F(index + 1, partitions)
        near = diameter / 2 - axial_radius * upper
        far = diameter / 2 + axial_radius * lower
        radial = radial_radius * sqrt_upper(1 - lower**2)
        cap = threshold_upper(near, radial)**2 + threshold_upper(far, radial)**2
        peak = max(peak, cap)

    budget = 1 - 1 / diameter**2
    if not peak < limit < budget:
        raise ArithmeticError("the angular budget was not certified")
    print(f"{partitions} intervals, sum of squared thresholds < {limit} < {budget}")


def certify_with_rational_yaws(partitions, specification=STANDARD):
    """Independently check the original signed wall comparisons."""
    diameter, axial_ratio, radial_ratio, _ = specification
    axial_radius, radial_radius = axial_ratio*diameter, radial_ratio*diameter
    norm = sqrt_upper(1 - 1 / diameter**2) - F(1, ROOT_SCALE)
    denominator = 2**18
    for index in range(partitions):
        lower, upper = F(index, partitions), F(index + 1, partitions)
        near = diameter / 2 - axial_radius * upper
        far = diameter / 2 + axial_radius * lower
        radius_squared = radial_radius**2 * (1 - lower**2)

        def passes(axial, reach):
            margin = axial * reach - 1
            return margin > 0 and margin**2 > radius_squared * (1 - reach**2)

        # The far wall test improves as the half-angle tangent increases.
        left, right = 0, denominator // 2
        while left < right:
            mid = (left + right) // 2
            sine = F(2 * mid * denominator, denominator**2 + mid**2)
            if passes(far, norm * sine):
                right = mid
            else:
                left = mid + 1
        squared = denominator**2 + left**2
        sine = F(2 * left * denominator, squared)
        cosine = F(denominator**2 - left**2, squared)
        if not (passes(near, norm * cosine) and passes(far, norm * sine)):
            raise ArithmeticError(f"no certified yaw on [{lower}, {upper}]")
    print(f"{partitions} intervals, strict wall comparisons using rational half-angle tangents")


def certify_profile_volume():
    """Sum the certified lengths over disjoint radial annuli for D = 4."""
    radial_steps, axial_scale = 1024, 10000
    integral = F(0)
    for index in range(1, radial_steps + 1):
        radial = F(index, 2 * radial_steps)
        left, right = 0, 9 * axial_scale // 10
        while left < right:
            mid = (left + right + 1) // 2
            axial = F(mid, axial_scale)
            cap = threshold_upper(2 - axial, radial)**2 + threshold_upper(2 + axial, radial)**2
            if cap < F(15, 16):
                left = mid
            else:
                right = mid - 1
        integral += F(left * (2 * index - 1), axial_scale * (2 * radial_steps)**2)
    volume = 2 * F(157, 50) * integral
    if volume <= F(41, 50):
        raise ArithmeticError("the profile volume bound was not certified")
    print(f"forbidden volume > {volume} > 41/50 for a chord of length 4")


def profile_radii(diameter, intervals, maximum_radius):
    """Generate inward radii at the specified chord fractions."""
    radii = []
    budget = 1 - 1 / diameter**2
    for index in range(1, intervals + 1):
        offset = F(index, 320)
        near = diameter * (F(1, 2) - offset)
        far = diameter * (F(1, 2) + offset)
        left, right = 0, maximum_radius
        while left < right:
            mid = (left + right + 1) // 2
            radial = F(mid, 10**6)
            if threshold_upper(near, radial)**2 + threshold_upper(far, radial)**2 < budget:
                left = mid
            else:
                right = mid - 1
        radii.append(left)
    print(*radii)


def certify_wall_overlap():
    """Test a perpendicular disk by excluding simultaneous wall allowances."""
    diameter, a, b, radius = F(4), F(2,5), F(3,5), F(43,100)

    def root_lower(value):
        return sqrt_upper(value)-F(1,ROOT_SCALE)

    horizontal = root_lower(diameter**2-1)
    assert a*root_lower(diameter**2-2) > 1+radius
    assert F(4,5)*b*horizontal > 1+radius

    def yaw(half_tangent):
        squared = half_tangent**2
        return (1-squared)/(1+squared), 2*half_tangent/(1+squared)

    def covers(lo, hi):
        cos_up, sin_lo = yaw(lo)
        cos_lo, sin_up = yaw(hi)
        cosine, sine = yaw((lo+hi)/2)
        x, y = horizontal*cosine, horizontal*sine
        first, second = a*x-1, b*y-1
        corner = (max(0,(1+x*x)*first-x*y*second),
                  max(0,(1+y*y)*second-x*y*first))
        for lam, mu in ((1,0),(0,1),corner):
            reach = horizontal*(lam*a*cos_lo+mu*b*sin_lo)-lam-mu
            dot_lo, dot_hi = lam*cos_lo-mu*sin_up, lam*cos_up-mu*sin_lo
            dot = max(0,dot_lo,-dot_hi)
            normal_squared = lam*lam+mu*mu-(horizontal*dot/diameter)**2
            if reach>0 and reach**2>radius**2*normal_squared:
                return True
        return False

    for count in (128,203):
        assert all(covers(F(i,2*count),F(i+1,2*count)) for i in range(count))

    def old_threshold_lower(axial):
        squared = axial**2+radius**2
        return (axial+radius*root_lower(squared-1))/squared

    assert old_threshold_lower(a*diameter)**2 + old_threshold_lower(b*diameter)**2 > F(15,16)
    print("Both yaw covers exclude the closed disk of radius 43/100 at fraction 3/5.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    method = parser.add_mutually_exclusive_group()
    method.add_argument("--alternate", action="store_true")
    method.add_argument("--profile-volume", action="store_true")
    method.add_argument("--profile-radii", action="store_true")
    method.add_argument("--diameter-radii", action="store_true")
    method.add_argument("--long", action="store_true")
    method.add_argument("--long-alternate", action="store_true")
    method.add_argument("--wall-overlap", action="store_true")
    args = parser.parse_args()
    if args.alternate:
        certify_with_rational_yaws(32771)
    elif args.profile_volume:
        certify_profile_volume()
    elif args.profile_radii:
        profile_radii(MIN_DIAMETER, 64, 600000)
    elif args.diameter_radii:
        profile_radii(F(87,20), 80, 800000)
    elif args.long:
        certify(8192, LONG)
    elif args.long_alternate:
        certify_with_rational_yaws(11003, LONG)
    elif args.wall_overlap:
        certify_wall_overlap()
    else:
        certify(24576)

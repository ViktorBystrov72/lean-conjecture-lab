"""Bound the normalized mask for a passing body with nearly maximal diameter."""

import argparse
from fractions import Fraction as F
from math import isqrt


DIAMETER_LOW = F(574456, 100000)
DIAMETER_HIGH = F(574457, 100000)
DIAMETER_DEFICIT = F(2, 10000000)
WALL_ERROR = F(1, 500)
ELLIPSOID_AXIAL = F(143, 100)
ELLIPSOID_TRANSVERSE = F(114, 100)
MIDPOINT_BALL = F(707, 500)
SQRT_TWO_UPPER = F(1414214, 10**6)
ROOT_SCALE = 10**6


def lower_sqrt(value):
    return F(isqrt(value.numerator * ROOT_SCALE**2 // value.denominator), ROOT_SCALE)


def upper_volume(grid, wall_switch=False):
    if wall_switch:
        assert DIAMETER_LOW**2 < 33 < DIAMETER_HIGH**2
        assert SQRT_TWO_UPPER**2 > 2
        assert (2*(MIDPOINT_BALL+SQRT_TWO_UPPER+7*DIAMETER_DEFICIT))**2+1 < (
            DIAMETER_LOW-DIAMETER_DEFICIT)**2
    total_length = F(0)
    radius_squared = ELLIPSOID_TRANSVERSE**2
    for i in range(grid):
        u_low, u_high = F(i, grid), F(i+1, grid)
        # Include every square meeting 0 <= v <= min(u, 1-u).
        for j in range(min(i+1, grid-i)+1):
            v_low, v_high = F(j, grid), F(j+1, grid)
            left_offset = (u_low + v_low / DIAMETER_HIGH - WALL_ERROR) / 4
            left_end = (u_high + v_high / DIAMETER_LOW + 1 + WALL_ERROR) / 4
            right_start = 1 - (u_high - v_low / DIAMETER_HIGH + 1 + WALL_ERROR) / 4
            right_offset = 1 - (u_low - v_high / DIAMETER_LOW - WALL_ERROR) / 4
            top = min(1, 1 + WALL_ERROR - 8*v_low / DIAMETER_HIGH)
            outer_radius = 2*(u_high**2 + v_high**2)
            root = lower_sqrt(max(F(0), 1 - outer_radius / radius_squared))
            removed = ELLIPSOID_AXIAL / DIAMETER_HIGH * root
            if wall_switch:
                ball = lower_sqrt(max(F(0), MIDPOINT_BALL**2-outer_radius))
                removed = max(removed, ball/DIAMETER_HIGH)
            for start, end in ((left_offset, left_end), (right_start, right_offset)):
                start, end = max(0, start), min(top, end)
                total_length += max(0, min(end, F(1, 2)-removed) - start)
                total_length += max(0, end - max(start, F(1, 2)+removed))
    return 4*DIAMETER_HIGH*total_length/grid**2 + 6*DIAMETER_DEFICIT


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid", type=int, default=512)
    parser.add_argument("--wall-switch", action="store_true")
    args = parser.parse_args()
    if args.grid < 1:
        parser.error("the grid denominator must be positive")
    bound = upper_volume(args.grid, args.wall_switch)
    print(bound)
    target = F(151, 100) if args.wall_switch else F(46, 25)
    if bound >= target:
        raise SystemExit("this grid does not certify the trial upper bound")


if __name__ == "__main__":
    main()

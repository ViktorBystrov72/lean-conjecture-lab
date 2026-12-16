"""Verify the axial range and height margins of the saved planar-axis motion."""

from fractions import Fraction as F
from pathlib import Path

import planar_axis as p


def half_angle(numerator):
    tangent = F(numerator, p.POSE_SCALE)
    denominator = 1 + tangent**2
    return (1 - tangent**2)/denominator, 2*tangent/denominator


def axial_bounds(knots):
    x, _, _, yaw, roll = knots[83]
    c, s = half_angle(yaw)
    cr, sr = half_angle(roll)
    assert c > 0
    # World x <= 1 at the first marker bounds the material coordinate -u above.
    max_s = (1-F(x,p.POSE_SCALE)-min(0,-s*cr)-min(0,s*sr))/c

    _, _, z, yaw, roll = knots[412]
    c, s = half_angle(yaw)
    cr, sr = half_angle(roll)
    assert s > 0
    # World z >= 0 at the second marker bounds u above.
    max_u = (F(z,p.POSE_SCALE)+max(0,c*sr)+max(0,c*cr))/s
    return -max_s, max_u


def height_margins(knots, lo, hi):
    subdivisions = 16
    margins = [p.WALL_SCALE, p.WALL_SCALE]
    for segment, (start,end) in enumerate(zip(knots,knots[1:])):
        if segment == p.SPLIT:
            start = (*start[:3],0,start[4])
        lower = segment < p.SPLIT
        wall = (1,-1,5) if lower else (1,1,1)
        left = tuple(subdivisions*x for x in start)
        for index in range(1,subdivisions+1):
            right = tuple((subdivisions-index)*a+index*b for a,b in zip(start,end))
            rows, _ = p.wall_controls(left,right,subdivisions,lower)
            signed_margin = min(d+min(a*lo,a*hi)+min(0,b)+min(0,c)
                                for a,b,c,d in rows[wall])
            margins[not lower] = min(margins[not lower],signed_margin)
            left = right
    return tuple(F(margin,p.WALL_SCALE) for margin in margins)


def verify_two_pose_neighborhood(knots, least_u, greatest_u):
    # At the trial ends the margins survive perturbing each affine
    # coefficient and translation by this amount in the entry frame.
    tolerance = F(1,32)
    upper_s, lower_s = F(1,10), F(-18,5)
    x_axial, _ = half_angle(knots[83][3])
    _, z_axial = half_angle(knots[412][3])
    assert min(x_axial,z_axial) > tolerance
    assert x_axial*(upper_s+least_u) > tolerance*(3+upper_s)
    assert z_axial*(-lower_s-greatest_u) > tolerance*(3-lower_s)
    assert (upper_s-lower_s)**2+2 < 16


def verify(knots):
    assert len(knots) == 512
    assert knots[0] == (-3*p.POSE_SCALE,0,0,0,0)
    least_u, greatest_u = axial_bounds(knots)
    lo, hi = F(17,1000), F(3271,1000)
    assert lo < least_u <= greatest_u < hi
    verify_two_pose_neighborhood(knots,least_u,greatest_u)
    lower_margin, upper_margin = height_margins(knots,lo,hi)
    assert lower_margin > F(3,5)
    assert upper_margin > F(126,1000)
    return lo, hi, lower_margin, upper_margin


def main():
    motion = Path(__file__).with_name("planar-axis-refined-motion.txt")
    knots = [tuple(map(int,row.split())) for row in motion.read_text().splitlines()]
    lo, hi, lower_margin, upper_margin = verify(knots)
    print(f"u in [{lo},{hi}]")
    print(f"Lower phase y <= 5 - {lower_margin}")
    print(f"Upper phase y >= 1 + {upper_margin}")
    print("The two pose rows with tolerance 1/32 still force diameter below four.")


if __name__ == "__main__":
    main()

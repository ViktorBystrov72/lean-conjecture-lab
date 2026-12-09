"""Whole-interval wall clauses for a motion whose axis stays in each bending plane."""

import argparse
from itertools import product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from constraints import (
    LOWER_ELBOW, POSE_SCALE, SPLIT, UPPER_ELBOW, WALL_SCALE,
    XMIN, YHIGH, YLOW, ZMAX, minimal_controls,
)


def convolve(first, second):
    """Multiply polynomials in 1-t and t in scaled Bernstein form."""
    coefficients = [0]*(len(first)+len(second)-1)
    for i, x in enumerate(first):
        for j, y in enumerate(second):
            coefficients[i+j] += x*y
    return tuple(coefficients)


def half_angle_controls(start, end, denominator):
    square = (start*start, start*end, end*end)
    weights = (1, 2, 1)
    unit = denominator**2
    cosine = tuple(w*(unit-x) for w,x in zip(weights,square))
    sine = (2*denominator*start, 2*denominator*(start+end), 2*denominator*end)
    norm = tuple(w*(unit+x) for w,x in zip(weights,square))
    if min(norm) <= 0:
        raise ArithmeticError("a denominator control is not positive")
    return cosine, sine, norm


def negative(values):
    return tuple(-x for x in values)


def wall_controls(left, right, subdivisions, lower):
    unit = subdivisions*POSE_SCALE
    ca, sa, da = half_angle_controls(left[3], right[3], unit)
    cb, sb, db = half_angle_controls(left[4], right[4], unit)
    f = convolve
    zero = (0,)*5
    if lower:
        matrix = ((f(ca,db), negative(f(sa,cb)), f(sa,sb)),
                  (f(sa,db), f(ca,cb), negative(f(ca,sb))),
                  (zero, f(da,sb), f(da,cb)))
    else:
        matrix = ((zero, negative(f(da,cb)), f(da,sb)),
                  (f(ca,db), negative(f(sa,sb)), negative(f(sa,cb))),
                  (f(sa,db), f(ca,sb), f(ca,cb)))

    # Elevate to degree five, including the product of the denominator
    # with the affine translation. The factors (1,1) represent 1-t + t.
    denominator = f(da,db)
    elevated = f(denominator,(1,1))
    region = LOWER_ELBOW if lower else UPPER_ELBOW
    rows = {}
    for axis,sign,threshold in dict.fromkeys(wall for clause in region for wall in clause):
        spatial = [tuple(sign*direction*WALL_SCALE*c//d
                         for c,d in zip(f(column,(1,1)),elevated))
                   for direction,column in zip((-1,1,1),matrix[axis])]
        translation = f(denominator,(left[axis],right[axis]))
        constant = tuple(sign*WALL_SCALE*(c-threshold*unit*d)//(unit*d)
                         for c,d in zip(translation,elevated))
        rows[axis,sign,threshold] = minimal_controls(zip(*spatial,constant))
    return rows, region


def single_arm_clauses(first_yaw, last_yaw, unit, lower):
    """Keep the whole subinterval in one arm if a yaw goes outside its quadrant."""
    extra = ()
    if min(first_yaw, last_yaw) < 0:
        extra += ((YLOW if lower else ZMAX,),)
    if max(first_yaw, last_yaw) > unit:
        extra += ((XMIN if lower else YHIGH,),)
    return extra


def generate(knots, subdivisions, single_arm=False):
    if knots[0] != (-3*POSE_SCALE,0,0,0,0) or knots[-1] != (
            0,6*POSE_SCALE,8*POSE_SCALE,POSE_SCALE,POSE_SCALE) or knots[SPLIT][3] != POSE_SCALE:
        raise ValueError("unexpected entrance, junction or exit")
    seen = set()
    for i,(start,end) in enumerate(zip(knots,knots[1:])):
        if i == SPLIT:
            # At the junction the upper yaw begins at zero. The fixed Rz
            # quarter-turn supplies the preceding phase's terminal yaw.
            start = (*start[:3],0,start[4])
        left = tuple(subdivisions*x for x in start)
        for k in range(1,subdivisions+1):
            right = tuple((subdivisions-k)*a+k*b for a,b in zip(start,end))
            rows,region = wall_controls(left,right,subdivisions,i<SPLIT)
            if single_arm:
                region += single_arm_clauses(left[3], right[3], subdivisions*POSE_SCALE, i<SPLIT)
            for clause in region:
                for choice in product(*(rows[wall] for wall in clause)):
                    if choice not in seen:
                        seen.add(choice)
                        yield choice
            left = right


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--motion", type=Path, default=HERE / "planar-axis-motion.txt")
    parser.add_argument("--subdivisions", type=int, default=64)
    parser.add_argument("--single-arm", action="store_true",
                        help="certify an entire arm at yaws outside the quadrant")
    args = parser.parse_args()
    knots = [tuple(map(int,row.split())) for row in args.motion.read_text().splitlines()]
    if len(knots) != 512 or any(len(row)!=5 for row in knots) or args.subdivisions<1:
        parser.error("supply 512 knots with five values each and positive subdivisions")
    clauses = list(generate(knots, args.subdivisions, single_arm=args.single_arm))
    print(len(clauses))
    for clause in clauses:
        print(len(clause), *(value for row in clause for value in row))


if __name__ == "__main__":
    main()

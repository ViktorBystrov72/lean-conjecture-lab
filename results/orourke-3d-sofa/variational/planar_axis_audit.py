"""Audit the planar-axis controls by exact quaternion evaluations."""

import argparse
from fractions import Fraction as F
from math import lcm
from pathlib import Path
import sys

from planar_axis import HERE, SPLIT, generate, wall_controls

sys.path.insert(0, str(HERE.parent))
from audit import ENTRY, EXIT, SCALE, UNIT, hamilton, undominated_controls


def interpolation_weights():
    # Each evaluation is scaled by 5^5. The columns represent (1-t)^(5-j) t^j.
    n = 6
    equations = [[F((5-i)**(5-j)*i**j) for j in range(n)] +
                 [F(i==j) for j in range(n)] for i in range(n)]
    for i in range(n):
        pivot = next(j for j in range(i,n) if equations[j][i])
        equations[i],equations[pivot] = equations[pivot],equations[i]
        equations[i] = [x/equations[i][i] for x in equations[i]]
        for j in range(n):
            if i != j:
                factor = equations[j][i]
                equations[j] = [x-factor*y for x,y in zip(equations[j],equations[i])]
    inverse = [row[n:] for row in equations]
    den = lcm(*(x.denominator for row in inverse for x in row))
    return tuple(tuple(int(x*den) for x in row) for row in inverse)


WEIGHTS = interpolation_weights()


def coefficients(values):
    return tuple(sum(w*x for w,x in zip(row,values)) for row in WEIGHTS)


def evaluate(left, right, sample, denominator, lower):
    p = tuple((5-sample)*x+sample*y for x,y in zip(left,right))
    unit = 5*denominator
    if lower:
        q = hamilton((unit,0,0,p[3]),(unit,p[4],0,0))
    else:
        q = hamilton(hamilton((unit,p[3],0,0),(1,0,0,1)),(unit,p[4],0,0))
    conj = (q[0],-q[1],-q[2],-q[3])
    norm = sum(x*x for x in q)
    axes = [(0,-1,0,0),(0,0,1,0),(0,0,0,1)]
    columns = [hamilton(hamilton(q,v),conj)[1:] for v in axes]
    return unit*norm, [tuple(unit*v[axis] for v in columns)+(p[axis]*norm,)
                       for axis in range(3)]


def independent_controls(left, right, subdivisions, lower):
    evaluations = [evaluate(left,right,j,subdivisions*UNIT,lower) for j in range(6)]
    norm = coefficients([d for d,_ in evaluations])
    if min(norm) <= 0:
        raise ArithmeticError("an independently reconstructed denominator is not positive")
    rotations = [[coefficients([rows[axis][i] for _,rows in evaluations]) for i in range(4)]
                 for axis in range(3)]
    region = ENTRY if lower else EXIT
    result = {}
    for axis,sign,boundary in dict.fromkeys(w for clause in region for w in clause):
        spatial = [tuple(sign*SCALE*x//d for x,d in zip(cs,norm)) for cs in rotations[axis][:3]]
        offset = tuple(sign*SCALE*(x-boundary*d)//d for x,d in zip(rotations[axis][3],norm))
        result[axis,sign,boundary] = set(undominated_controls(zip(*spatial,offset)))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--motion", type=Path, default=HERE / "planar-axis-motion.txt")
    parser.add_argument("--subdivisions", type=int, default=64)
    parser.add_argument("--single-arm", action="store_true",
                        help="also audit all singleton controls required at non-quadrant yaws")
    args = parser.parse_args()
    knots = [tuple(map(int,line.split())) for line in args.motion.read_text().splitlines()]
    divisions = args.subdivisions
    if len(knots)!=512 or any(len(row)!=5 for row in knots) or divisions<1:
        parser.error("supply 512 knots with five values each and positive subdivisions")
    required = set()
    for i,(start,end) in enumerate(zip(knots,knots[1:])):
        if i == SPLIT:
            start = (*start[:3],0,start[4])
        a = tuple(divisions*x for x in start)
        for j in range(1,divisions+1):
            b = tuple((divisions-j)*x+j*y for x,y in zip(start,end))
            expected = independent_controls(a,b,divisions,i<SPLIT)
            actual,_ = wall_controls(a,b,divisions,i<SPLIT)
            if expected != {wall:set(rows) for wall,rows in actual.items()}:
                raise ArithmeticError(f"control mismatch at segment {i}, subdivision {j}")
            if args.single_arm:
                # With affine half-angle interpolation the earliest/latest
                # offending yaw occurs at an endpoint. Use the world incoming
                # and outgoing walls of the corresponding bend.
                entry_wall, exit_wall = (((1,-1,1), (0,1,0)) if i < SPLIT
                                         else ((2,-1,1), (1,1,5)))
                if a[3] < 0 or b[3] < 0:
                    required.update((row,) for row in expected[entry_wall])
                if a[3] > UNIT*divisions or b[3] > UNIT*divisions:
                    required.update((row,) for row in expected[exit_wall])
            a = b
    print(f"Independent controls agree on {(len(knots)-1)*divisions} time intervals.")
    if args.single_arm:
        count = len(required)
        for clause in generate(knots, divisions, single_arm=True):
            required.discard(clause)
        if required:
            raise ArithmeticError("a required single-arm control is missing")
        print(f"All {count} independently reconstructed single-arm clauses are present.")


if __name__ == "__main__":
    main()

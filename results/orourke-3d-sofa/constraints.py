"""Emit sufficient integer half-space clauses for a continuous rigid motion."""

import argparse
from itertools import product
from pathlib import Path

POSE_SCALE = 10**6
WALL_SCALE = 2**24


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def rotation(q):
    """Numerator of the quaternion rotation, acting on column vectors."""
    w, i, j, k = q
    return ((w*w+i*i-j*j-k*k, 2*(i*j-w*k), 2*(i*k+w*j)),
            (2*(i*j+w*k), w*w-i*i+j*j-k*k, 2*(j*k-w*i)),
            (2*(i*k-w*j), 2*(j*k+w*i), w*w-i*i-j*j+k*k))


def plus(a, b):
    return tuple(x+y for x, y in zip(a, b))


def mix(a, b, k, n):
    return tuple((n-k)*x+k*y for x, y in zip(a, b))


# Each entry denotes sign * (world_coordinate - threshold) >= 0.
XMAX, YMIN, YMAX, ZMIN = (0,-1,1), (1,1,0), (1,-1,6), (2,1,0)
XMIN, YLOW, YHIGH, ZMAX = (0,1,0), (1,-1,1), (1,1,5), (2,-1,1)
LOWER_ELBOW = ((XMAX,), (YMIN,), ((1,-1,5),), (ZMIN,), (ZMAX,), (XMIN,YLOW))
UPPER_ELBOW = ((XMIN,), (XMAX,), ((1,1,1),), (YMAX,), (ZMIN,), (YHIGH,ZMAX))
SPLIT = 210


def minimal_controls(controls):
    """Keep the controls that imply the rest on the full material block."""
    unique = tuple(dict.fromkeys(controls))
    retained = []
    for row in unique:
        for other in unique:
            if row == other:
                continue
            diff = tuple(x-y for x,y in zip(row,other))
            if diff[-1]+sum(side*min(0,d) for side,d in zip((4,1,1),diff)) >= 0:
                break
        else:
            retained.append(row)
    return tuple(retained)


def walls(a, b, pa, pb, n, clauses, full_controls=False):
    """Cubic Bernstein controls of D(s) times each signed wall distance.

    a,b are quaternion knots; pa,pb are translations in 1/(n*POSE_SCALE)
    units. Return one affine lower bound or the separate cubic controls for
    each wall. The material point in Tang's frame is (-u,v,w).
    """
    ra, rb, rab = rotation(a), rotation(b), rotation(plus(a,b))
    d0, d1, d2 = dot(a,a), dot(a,b), dot(b,b)
    if min(d0, d1, d2) <= 0:
        raise ValueError("the homogeneous interpolation requires positive weights")
    # den[j] is the quadratic D elevated to degree three, with its two
    # interior controls multiplied by 3 to avoid fractions.
    den = (d0, d0+2*d1, 2*d1+d2, d2)
    result = {}
    for axis in range(3):
        columns = []
        for col in range(3):
            left, right = ra[axis][col], rb[axis][col]
            twice_mixed = rab[axis][col] - left - right
            cols = (left, left+twice_mixed, twice_mixed+right, right)
            columns.append(tuple(-x for x in cols) if col == 0 else cols)
        # Product of quadratic D with linear translation, in Bernstein form.
        la, lb = pa[axis], pb[axis]
        translation = (d0*la, d0*lb+2*d1*la, 2*d1*lb+d2*la, d2*lb)
        unit = n*POSE_SCALE
        for ax, sign, threshold in (wall for clause in clauses for wall in clause):
            if ax != axis:
                continue
            scaled = [tuple((sign*WALL_SCALE*x)//d for x,d in zip(col,den))
                      for col in columns]
            scaled.append(tuple((sign*WALL_SCALE*(x-threshold*unit*d))//(unit*d)
                                for x,d in zip(translation,den)))
            result[ax,sign,threshold] = (minimal_controls(zip(*scaled)) if full_controls
                                         else tuple(min(col) for col in scaled))
    return result


def generate(knots, subdivisions, full_controls=False):
    # Strong traversal of the entire initial block is an exact endpoint check:
    # the terminal rotation sends (x,y,z) to (z,-y,x).
    if knots[0] != (-3000000,0,0,1000000,0,0,0):
        raise ValueError("unexpected entry pose")
    if knots[-1][:3] != (0,6000000,8000000):
        raise ValueError("unexpected exit translation")
    w,i,j,k = knots[-1][3:]
    if w or j or not i or k != i:
        raise ValueError("unexpected exit orientation")
    seen = set()
    for segment, (start, end) in enumerate(zip(knots,knots[1:])):
        # Put the first stage in the lower elbow, the second in the upper
        # elbow. These extra cuts allow a straight transfer for every M >= 3.
        clauses = LOWER_ELBOW if segment < SPLIT else UPPER_ELBOW
        a = mix(start,end,0,subdivisions)
        for k in range(1,subdivisions+1):
            b = mix(start,end,k,subdivisions)
            rows = walls(a[3:],b[3:],a[:3],b[:3],subdivisions,clauses,full_controls)
            for clause in clauses:
                options = (rows[wall] if full_controls else (rows[wall],) for wall in clause)
                for line in product(*options):
                    if line not in seen:
                        seen.add(line)
                        yield line
            a = b


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--subdivisions", type=int, default=8)
    parser.add_argument("--motion", type=Path, default=Path(__file__).with_name("motion.txt"))
    parser.add_argument("--controls", action="store_true",
                        help="retain separate cubic Bernstein controls")
    args = parser.parse_args()
    if args.subdivisions < 1:
        parser.error("subdivisions must be positive")
    knots = [tuple(map(int, row.split())) for row in
             args.motion.read_text().splitlines()]
    if len(knots) != 512 or any(len(row) != 7 for row in knots):
        raise ValueError("expected translation and quaternion at each knot")
    clauses = list(generate(knots,args.subdivisions,args.controls))
    print(len(clauses))
    for clause in clauses:
        print(len(clause), *(coef for wall in clause for coef in wall))

"""Reconstruct the support-guided translations of a phased quaternion motion."""

import argparse
from fractions import Fraction
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from constraints import rotation


def convex_hull(points):
    """Vertices of the 2D hull, sufficient for every linear support query."""
    points = sorted(set(points))
    if len(points) <= 1:
        return points

    def chain(sequence):
        hull = []
        for x, y in sequence:
            while len(hull) >= 2:
                a, b = hull[-2]
                c, d = hull[-1]
                if (c-a)*(y-b) > (d-b)*(x-a):
                    break
                hull.pop()
            hull.append((x, y))
        return hull

    return chain(points)[:-1] + chain(reversed(points))[:-1]


def support_points(columns):
    # Each column represents material (-u,v,w). Right and left x ends and the
    # four y,z displacements of a unit cell determine its exact extrema.
    current_z = None
    levels = []
    row = []
    for line in columns:
        left, right, y, z = map(int, line.split())
        if z != current_z:
            if row:
                levels.extend((x, y0, current_z) for x, y0 in convex_hull(row))
            row = []
            current_z = z
        row.extend(((-left, y), (-right, y)))
    if row:
        levels.extend((x, y0, current_z) for x, y0 in convex_hull(row))
    if not levels:
        raise ValueError("empty set of certified cubes")
    return levels


def extrema(rot_row, points, denom):
    a, b, c = rot_row
    values = [a*x+b*y+c*z for x,y,z in points]
    least = min(values) + min(0,b) + min(0,c)
    largest = max(values) + max(0,b) + max(0,c)
    return Fraction(10**6*least,denom), Fraction(10**6*largest,denom)


def fade(index, low, high):
    return max(0, min(1, Fraction(index-low,25), Fraction(high-index,25)))


def updated(knots, grid, points):
    for index, knot in enumerate(knots):
        quat = knot[3:]
        denom = grid * sum(q*q for q in quat)
        (lx,hx),(ly,hy),(lz,hz) = [extrema(row,points,denom) for row in rotation(quat)]
        if index < 210:
            targets = (10**6-hx, -ly, (10**6-hz-lz)/2)
            weight = fade(index,50,210)
        else:
            targets = ((10**6-hx-lx)/2, 6*10**6-hy, -lz)
            weight = fade(index,210,460)
        yield (*[round(old+weight*(new-old)) for old,new in zip(knot[:3],targets)],*quat)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid", type=int, required=True)
    parser.add_argument("--subdivisions", type=int, required=True)
    parser.add_argument("--motion", type=Path, default=ROOT/"motion.txt")
    opt = parser.parse_args()
    knots = [tuple(map(int, line.split())) for line in opt.motion.read_text().splitlines()]
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        exe = tmp/"columns"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                        ROOT/"recount.cpp", "-o", exe],check=True)
        with (tmp/"clauses").open("w+") as clauses, (tmp/"columns.txt").open("w+") as bounds:
            subprocess.run([sys.executable, ROOT/"constraints.py", "--motion", opt.motion,
                            "--subdivisions", str(opt.subdivisions)], stdout=clauses,check=True)
            clauses.seek(0)
            subprocess.run([exe, str(opt.grid), "--column-bounds"], stdin=clauses,
                           stdout=bounds,check=True)
            bounds.seek(0)
            points = support_points(bounds)
    for knot in updated(knots,opt.grid,points):
        print(*knot)


if __name__ == "__main__":
    main()

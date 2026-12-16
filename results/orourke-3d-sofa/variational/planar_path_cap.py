"""Upper bound for the saved planar-axis pose path from exact rational samples."""

import argparse
from fractions import Fraction as F
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from phase_bounds import verify
from planar_axis import LOWER_ELBOW, POSE_SCALE, SPLIT, UPPER_ELBOW, WALL_SCALE


HERE = Path(__file__).resolve().parent


def half_angle(tangent):
    denominator = 1 + tangent**2
    return (1-tangent**2)/denominator, 2*tangent/denominator


def rotation(yaw, roll, lower):
    ca, sa = half_angle(yaw)
    cb, sb = half_angle(roll)
    if lower:
        return ((ca,-sa*cb,sa*sb), (sa,ca*cb,-ca*sb), (0,sb,cb))
    return ((0,-cb,sb), (ca,-sa*sb,-sa*cb), (sa,ca*sb,ca*cb))


def outer_rows(knots, grid, longitudinal, subdivisions):
    ratio = longitudinal//grid
    denominator = subdivisions*POSE_SCALE
    for index,(start,end) in enumerate(zip(knots,knots[1:])):
        if index == SPLIT:
            start = (*start[:3],0,start[4])
        lower = index < SPLIT
        region = LOWER_ELBOW if lower else UPPER_ELBOW
        walls = tuple(dict.fromkeys(wall for clause in region for wall in clause))
        for step in range(subdivisions):
            x,y,z,yaw,roll = (F((subdivisions-step)*a+step*b,denominator)
                             for a,b in zip(start,end))
            matrix = rotation(yaw,roll,lower)
            translation = (x,y,z)
            rows = {}
            for axis,sign,threshold in walls:
                s,u,v = matrix[axis]
                a,b,c = ((sign*WALL_SCALE*value).__ceil__() for value in (-s,u,v))
                d = (sign*WALL_SCALE*(translation[axis]-threshold)).__ceil__()
                # The maximum difference on one cell of the rounded row
                # makes the minimum test necessary for a cell meeting the body.
                variation = abs(a)+ratio*(abs(b)+abs(c))
                rows[axis,sign,threshold] = (a,b,c,d+(variation+longitudinal-1)//longitudinal)
            yield from (tuple(rows[wall] for wall in clause) for clause in region)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid",type=int,default=4096)
    parser.add_argument("--longitudinal-grid",type=int,default=32768)
    parser.add_argument("--subdivisions",type=int,default=32)
    options = parser.parse_args()
    grid, longitudinal = options.grid, options.longitudinal_grid
    if (grid < 1 or grid > 8192 or grid & (grid-1) or longitudinal < grid
            or longitudinal > 1 << 22 or longitudinal & (longitudinal-1)
            or options.subdivisions < 1):
        parser.error("supply supported powers of two for both grids and positive subdivisions")

    motion = HERE/"planar-axis-refined-motion.txt"
    knots = [tuple(map(int,row.split())) for row in motion.read_text().splitlines()]
    verify(knots)
    clauses = sorted(set(outer_rows(knots,grid,longitudinal,options.subdivisions)))
    with TemporaryDirectory() as directory:
        executable = Path(directory)/"recount"
        source = HERE.parent/"recount.cpp"
        subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3",source,"-o",executable],
                       check=True)
        constraints = Path(directory)/"walls.txt"
        with constraints.open("w") as output:
            print(len(clauses),file=output)
            for clause in clauses:
                print(len(clause),*(value for row in clause for value in row),file=output)
        with constraints.open() as data:
            report = subprocess.check_output([executable,str(grid),"--longitudinal-grid",
                                              str(longitudinal)],stdin=data,text=True)
    count = int(dict(line.split() for line in report.splitlines())["cells"])
    if (grid,longitudinal,options.subdivisions) == (4096,32768,32):
        assert count == 1038950685843
    print(f"Fixed-path volume at most {count}/{grid*grid*longitudinal}.")


if __name__ == "__main__":
    main()

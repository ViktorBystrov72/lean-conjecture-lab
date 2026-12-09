"""Outer volume bound for the saved motion, using only necessary knot constraints."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from constraints import POSE_SCALE, WALL_SCALE, rotation

WALLS = (((0, -1, 1),), ((1, 1, 0),), ((1, -1, 6),), ((2, 1, 0),),
         ((0, 1, 0), (1, -1, 1)), ((1, 1, 5), (2, -1, 1)))


def ceil_ratio(num, den):
    return -((-num) // den)


def outer_clauses(knots, grid, right_edge, subdivisions):
    # Material coordinates on this block are (right_edge-u, v, w).
    # u,v,w are nonnegative, so rounding every coefficient up is safe.
    clauses = set()
    for start, end in zip(knots, knots[1:]):
        for k in range(subdivisions):
            knot = [(subdivisions-k)*x + k*y for x,y in zip(start,end)]
            q = knot[3:]
            norm = sum(x*x for x in q)
            if not norm:
                raise ValueError("invalid quaternion")
            matrix = rotation(q)
            rows = {}
            for axis, sign, offset in (w for clause in WALLS for w in clause):
                x, y, z = matrix[axis]
                unit = subdivisions * POSE_SCALE
                coef = [ceil_ratio(sign*WALL_SCALE*a, norm) for a in (-x, y, z)]
                num = (right_edge*x - offset*norm)*unit + knot[axis]*norm
                const = ceil_ratio(sign*WALL_SCALE*num, unit*norm)
                # The two cube extrema of this affine function differ by this
                # range before rounding. recount.cpp tests the minimum.
                const += ceil_ratio(sum(map(abs, coef)), grid)
                rows[axis, sign, offset] = (*coef, const)
            clauses.update(tuple(rows[w] for w in clause) for clause in WALLS)
    return clauses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--grid", type=int, default=1024)
    parser.add_argument("--subdivisions", type=int, default=1)
    parser.add_argument("--motion", type=Path, default=ROOT / "motion.txt")
    options = parser.parse_args()
    if options.subdivisions < 1:
        parser.error("subdivisions must be positive")
    grid = options.grid
    if grid < 1 or grid > 8192 or grid & (grid-1):
        parser.error("grid must be a power of two up to 8192")
    knots = [tuple(map(int, row.split())) for row in options.motion.read_text().splitlines()]
    if knots[0] != (-3000000,0,0,1000000,0,0,0) or knots[-1] != (0,6000000,8000000,0,707107,0,707107):
        raise ValueError("endpoint frame no longer matches the material covering blocks")
    total = 0
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "count"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                        ROOT / "recount.cpp", "-o", exe], check=True)
        for right in (-4, 0, 4):
            rows = outer_clauses(knots, grid, right, options.subdivisions)
            lines = [str(len(rows))]
            for clause in sorted(rows):
                lines.append(" ".join(map(str, (len(clause), *(a for wall in clause for a in wall)))))
            output = subprocess.check_output([exe, str(grid)], text=True, input="\n".join(lines))
            fields = dict(line.split() for line in output.splitlines())
            count = int(fields["cells"])
            total += count
            print(f"Material x in [{right-4},{right}]: {count} possible cells", flush=True)
    print(f"Fixed-path volume at most {total}/{grid**3}.")
    if options.motion.resolve() != (ROOT / "motion.txt").resolve():
        return
    if (grid, options.subdivisions) == (8192, 32) and total != 1036507541899:
        raise ArithmeticError("unexpected refined outer count")
    if (grid, options.subdivisions) == (4096, 8) and total != 129659887585:
        raise ArithmeticError("unexpected fine outer count")
    if (grid, options.subdivisions) == (1024, 1):
        if total != 2036998123 or 10*total >= 19*grid**3:
            raise ArithmeticError("unexpected outer count")


if __name__ == "__main__":
    main()

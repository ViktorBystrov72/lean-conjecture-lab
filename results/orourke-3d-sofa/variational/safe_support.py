"""Regenerate a translation update that preserves the old whole-cell proof."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile

from path_cap import outer_clauses
from support_knots import ROOT, support_points
from constraints import POSE_SCALE, SPLIT, WALL_SCALE, XMAX, YMAX, YMIN, ZMIN, walls

# Rounding down the four affine coefficients costs less than 7 scale units
# on [0,4] x [0,1] x [0,1]. Keep at least 10 before recertifying.
ROUNDING_MARGIN = 10


def outer_vertices(knots, grid, subdivisions, directory, compiler):
    counter = directory / "columns"
    subprocess.run([compiler, "-std=c++17", "-O3", ROOT / "recount.cpp", "-o", counter],
                   check=True)
    clauses = sorted(outer_clauses(knots, grid, 0, subdivisions))
    with tempfile.TemporaryFile(mode="w+") as source, tempfile.TemporaryFile(mode="w+") as columns:
        print(len(clauses), file=source)
        for clause in clauses:
            print(len(clause), *(x for row in clause for x in row), file=source)
        source.seek(0)
        subprocess.run([counter, str(grid), "--column-bounds"], stdin=source, stdout=columns,
                       check=True)
        columns.seek(0)
        return support_points(columns)


def outer_walls(segment):
    return (XMAX, YMIN) if segment < SPLIT else (YMAX, ZMIN)


def safe_motion(knots, grid, vertices, directory, compiler):
    vertex_file = directory / "hull.txt"
    vertex_file.write_text("".join(f"{-x} {y} {z}\n" for x, y, z in vertices))
    executable = directory / "extrema"
    subprocess.run([compiler, "-std=c++17", "-O3", Path(__file__).with_name("support_extrema.cpp"),
                    "-o", executable], check=True)

    rows, groups = [], []
    for i, (start, end) in enumerate(zip(knots, knots[1:])):
        checked = outer_walls(i)
        controls = walls(start[3:], end[3:], start[:3], end[:3], 1,
                         tuple((wall,) for wall in checked), full_controls=True)
        for wall in checked:
            first = len(rows)
            rows.extend((a, b, c, d*grid) for a, b, c, d in controls[wall])
            groups.append((i, wall, first, len(rows)))
    payload = "".join(" ".join(map(str, row))+"\n" for row in rows)
    output = subprocess.check_output([executable, vertex_file], input=payload, text=True)
    minima = list(map(int, output.split()))
    if len(minima) != len(rows):
        raise ArithmeticError("missing support extrema")

    budgets = {}
    for segment, wall, first, last in groups:
        slack = min(minima[first:last]) - ROUNDING_MARGIN*grid
        budgets[segment, wall] = max(0, slack*POSE_SCALE//(WALL_SCALE*grid))

    for i, knot in enumerate(knots):
        shift = [0, 0, 0]
        if i not in (0, SPLIT, len(knots)-1):
            for wall in outer_walls(i):
                axis, sign, _ = wall
                shift[axis] = -sign*min(budgets[i-1, wall], budgets[i, wall])
        yield tuple(old+change for old, change in zip(knot[:3], shift)) + knot[3:]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--outer-grid", type=int, default=2048)
    parser.add_argument("--outer-subdivisions", type=int, default=16)
    options = parser.parse_args()
    if options.outer_subdivisions < 1:
        parser.error("subdivisions must be positive")
    source = Path(__file__).with_name("support-motion.txt")
    knots = [tuple(map(int, row.split())) for row in source.read_text().splitlines()]
    compiler = os.environ.get("CXX", "c++")
    with tempfile.TemporaryDirectory() as directory:
        directory = Path(directory)
        vertices = outer_vertices(knots, options.outer_grid, options.outer_subdivisions,
                                  directory, compiler)
        for knot in safe_motion(knots, options.outer_grid, vertices, directory, compiler):
            print(*knot)


if __name__ == "__main__":
    main()

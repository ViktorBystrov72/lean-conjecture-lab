"""Independently reconstruct the K4 certificate inequalities and audit a coarse grid.

Uses only Python's standard library and a C++17 compiler (CXX or c++).
Four exact values determine each cubic, so the coefficient check covers every
time in every subinterval. The small independent lattice count checks the
octree implementation separately.
"""

import argparse
import itertools
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SCALE = 2**24
UNIT = 10**6
# (coordinate index, sign, wall location), in corridor coordinates.
ENTRY = (((0, -1, 1),), ((1, 1, 0),), ((1, -1, 5),), ((2, 1, 0),),
         ((2, -1, 1),), ((0, 1, 0), (1, -1, 1)))
EXIT = (((0, 1, 0),), ((0, -1, 1),), ((1, 1, 1),), ((1, -1, 6),),
        ((2, 1, 0),), ((1, 1, 5), (2, -1, 1)))


def hamilton(a, b):
    w, x, y, z = a
    s, i, j, k = b
    return (w*s - x*i - y*j - z*k, w*i + x*s + y*k - z*j,
            w*j - x*k + y*s + z*i, w*k + x*j - y*i + z*s)


def cubic_controls(values):
    """Eighteen times the four Bernstein coefficients of a cubic.

    Its values at 1/3 and 2/3 have weights (8,12,6,1)/27 and
    (1,6,12,8)/27 respectively. Solve the two remaining linear equations.
    """
    v0, v1, v2, v3 = values
    a = 27*v1 - 8*v0 - v3
    b = 27*v2 - v0 - 8*v3
    return (18*v0, 2*a-b, 2*b-a, 18*v3)


def homogeneous_pose(left, right, index, total):
    # The position is p/(total*UNIT). The quaternion is homogeneous.
    p = tuple(x*(total-index) + y*index for x, y in zip(left, right))
    q = p[3:]
    conjugate = (q[0], -q[1], -q[2], -q[3])
    norm2 = sum(x*x for x in q)
    material_axes = ((0, -1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    axes = [hamilton(hamilton(q, v), conjugate)[1:] for v in material_axes]
    denominator = total*UNIT*norm2
    numerators = [
        tuple(total*UNIT*a[i] for a in axes) + (p[i]*norm2,) for i in range(3)
    ]
    return denominator, numerators


def undominated_controls(rows):
    vertices = tuple(itertools.product((0,4), (0,1), (0,1)))
    values = {r: tuple(r[0]*u+r[1]*v+r[2]*w+r[3] for u,v,w in vertices)
              for r in rows}
    return [r for r, value in values.items()
            if not any(s != r and all(x>=y for x,y in zip(value, other))
                       for s, other in values.items())]


def audit_clauses(knots, subdivisions, full_controls=False):
    all_clauses = set()
    for index, (left, right) in enumerate(zip(knots, knots[1:])):
        conditions = ENTRY if index < 210 else EXIT
        wall_types = {w for c in conditions for w in c}
        for k in range(subdivisions):
            poses = [homogeneous_pose(left, right, 3*k+j, 3*subdivisions) for j in range(4)]
            den = cubic_controls([d for d, _ in poses])
            if min(den) <= 0:
                raise ArithmeticError("the quaternion denominator is not certified positive")
            coefficient = {}
            for i, sign, offset in wall_types:
                columns = []
                for j in range(4):
                    values = [sign*(rows[i][j] - (d*offset if j == 3 else 0))
                              for d, rows in poses]
                    numer = cubic_controls(values)
                    columns.append(tuple(SCALE*x//y for x, y in zip(numer, den)))
                coefficient[i, sign, offset] = (undominated_controls(zip(*columns))
                                                 if full_controls else [tuple(map(min, columns))])
            for clause in conditions:
                all_clauses.update(itertools.product(*(coefficient[w] for w in clause)))
    return all_clauses


def read_clauses(blob):
    lines = blob.decode().splitlines()
    if len(lines) != int(lines[0])+1:
        raise ValueError("clause count mismatch")
    result = set()
    for line in lines[1:]:
        count, *entries = map(int, line.split())
        if count not in (1, 2) or len(entries) != 4*count:
            raise ValueError("malformed clause")
        result.add(tuple(tuple(entries[i:i+4]) for i in range(0, len(entries), 4)))
    return result


def coarse_count(clauses, n):
    # Give lattice vertices and cube anchors a common nonperiodic indexing.
    sx = 4*n+1
    sz = sx*(n+1)
    offsets = [x+sx*y+sz*z for x, y, z in itertools.product(range(2), repeat=3)]
    anchors = {(x, y, z) for x in range(4*n) for y in range(n) for z in range(n)}
    mask = sum(1 << (x+sx*y+sz*z) for x, y, z in anchors)
    cache = {}

    def one_wall(w):
        if w in cache:
            return cache[w]
        a, b, c, d = w
        # Directly evaluate vertices. A cube passes iff all eight vertices pass.
        vertices = 0
        for z in range(n+1):
            for y in range(n+1):
                threshold = b*y+c*z+d*n
                row = sum(1 << x for x in range(sx) if a*x+threshold >= 0)
                vertices |= row << (sx*y+sz*z)
        cubes = vertices
        for offset in offsets[1:]:
            cubes &= vertices >> offset
        cache[w] = cubes
        return cubes

    for clause in clauses:
        allowed = 0
        for wall in clause:
            allowed |= one_wall(wall)
        mask &= allowed
    active = {p for p in anchors if mask >> (p[0]+sx*p[1]+sz*p[2]) & 1}
    total = len(active)
    counts = []
    while active:
        start = active.pop()
        stack = [start]
        size = 0
        while stack:
            p = stack.pop()
            size += 1
            for i in range(3):
                for step in (-1, 1):
                    q = (*p[:i], p[i]+step, *p[i+1:])
                    if q in active:
                        active.remove(q)
                        stack.append(q)
        counts.append(size)
    return total, len(counts), max(counts, default=0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--subdivisions", type=int, default=8)
    parser.add_argument("--grid", type=int, default=4, choices=[2, 4, 8, 16])
    parser.add_argument("--motion", type=Path, default=HERE / "motion.txt")
    parser.add_argument("--controls", action="store_true")
    options = parser.parse_args()
    if options.subdivisions < 1:
        parser.error("--subdivisions must be positive")
    knots = [tuple(map(int, row.split())) for row in options.motion.read_text().splitlines()]
    command = [sys.executable, HERE / "constraints.py", "--subdivisions", str(options.subdivisions),
               "--motion", options.motion]
    if options.controls:
        command.append("--controls")
    actual = subprocess.check_output(command)
    independent = audit_clauses(knots, options.subdivisions, options.controls)
    if read_clauses(actual) != independent:
        raise ValueError("the independently reconstructed inequalities differ")
    printed = coarse_count(independent, options.grid)
    with tempfile.TemporaryDirectory() as directory:
        exe = Path(directory) / "carve"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O2", HERE / "verify.cpp",
                        "-o", exe], check=True)
        output = subprocess.check_output([exe, str(options.grid)], input=actual).decode().splitlines()
    verified = dict(line.split() for line in output)
    if tuple(int(verified[k]) for k in ("cells", "components", "largest")) != printed:
        raise ValueError("the independently enumerated components differ")
    print(f"All {len(independent)} distinct K4 clauses agree on {(len(knots)-1)*options.subdivisions} intervals.")
    print(f"Grid 1/{options.grid}: cubes={printed[0]}, components={printed[1]}, largest={printed[2]}.")


if __name__ == "__main__":
    main()

"""Finite integer coefficients for the distant-turn volume series.

Small witnesses are quick to check. The cut proofs take longer.
The general algorithm implements the definition in exponential time.
No endpoint sampling is used to justify the motion inside rotation cells.
See REMOTE_GRID.md for the interpolation proof and the error bound.
"""

import argparse
from fractions import Fraction
from itertools import combinations, product
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def sites(n):
    return product(range(6 * n), range(n), range(n))


def connected(points):
    """Connectivity of the union of *closed* cubes, including corners."""
    left = set(points)
    if not left:
        return False
    stack = [left.pop()]
    while stack:
        x, y, z = stack.pop()
        for a, b, c in product(range(-1, 2), repeat=3):
            v = (x + a, y + b, z + c)
            if v in left:
                left.remove(v)
                stack.append(v)
    return not left


def canonical(q, m):
    """Use the antipodal representative with positive fixed coordinate."""
    if len(q) != 4 or sum(abs(x) == m for x in q) != 1:
        raise ValueError("expected one face coordinate")
    if any(abs(x) != m and (abs(x) >= m or x % 2 != 1) for x in q):
        raise ValueError("invalid center")
    return q if m in q else tuple(-x for x in q)


def ranges(q, m):
    return [(x, x) if abs(x) == m else (x - 1, x + 1) for x in q]


def neighbors(q, m):
    """The closed boxes can meet along a face, an edge or just one point."""
    bounds = ranges(q, m)
    for face, (lo, hi) in enumerate(bounds):
        if lo != -m and hi != m:
            continue
        axes = []
        for j, (a, b) in enumerate(bounds):
            if face == j:
                axes.append((m if hi == m else -m,))
            elif a == b:
                axes.append((m - 1 if a > 0 else 1 - m,))
            else:
                axes.append(range(max(1 - m, a - 1), min(m - 1, b + 1) + 1, 2))
        for v in product(*axes):
            yield canonical(v, m)


def joint(q, r, m):
    """A rational junction of two cells, allowing opposite signs."""
    for sign in (1, -1):
        other = tuple(sign * x for x in r)
        pairs = list(zip(ranges(q, m), ranges(other, m)))
        if all(max(a, c) <= min(b, d) for (a, b), (c, d) in pairs):
            return tuple(max(a, c) for (a, _), (c, _) in pairs), other
    raise ValueError("disjoint rotation cells")


def rotate(q, p):
    """Return |q|^2 R(q) p via the quaternion vector product."""
    a, b, c, d = q
    x, y, z = p
    norm = a*a + b*b + c*c + d*d
    u, v, w = c*z - d*y, d*x - b*z, b*y - c*x
    return (norm*x + 2*(a*u + c*w - d*v),
            norm*y + 2*(a*v + d*u - b*w),
            norm*z + 2*(a*w + b*v - c*u))


def tests(n, points, q):
    """Lower, upper and y-width tests at the cell center in site units."""
    x, y, z = zip(*(rotate(q, p) for p in points))
    xmax, ymin, ymax, zmin = max(x), min(y), max(y), min(z)
    t = (n + 2) * sum(a*a for a in q)
    lower = max(z) - zmin <= t and all(
        xmax - a <= t or b - ymin <= t for a, b in zip(x, y))
    upper = xmax - min(x) <= t and all(
        c - zmin <= t or ymax - b <= t for b, c in zip(y, z))
    return lower, upper, ymax - ymin <= t


def rotation_legs(n, points, walk):
    """Give homogeneous quaternion segments with a label for each segment.

    Use the support translations (4) of REMOTE_NORMALIZATION.md throughout.
    At a change of label insert the straight height move at the junction.
    """
    m = 80 * n
    points = set(points)
    if not points or not all(0 <= x < 6*n and 0 <= y < n and 0 <= z < n
                             for x, y, z in points) or not connected(points):
        raise ValueError("invalid material set")
    if not walk or walk[0][0] != 0 or walk[-1][0] != 1:
        raise ValueError("wrong endpoint labels")
    prev = (m, 0, 0, 0)
    legs = []
    for index, (label, q) in enumerate(walk):
        q = canonical(q, m)
        if label not in (0, 1) or not tests(n, points, q)[label]:
            raise ValueError(f"infeasible cell at {index}")
        if index == 0:
            if not all(lo <= a <= hi for a, (lo, hi) in zip(prev, ranges(q, m))):
                raise ValueError("the first cell must contain the identity")
            end = prev
        else:
            end, q = joint(prev, q, m)
            legs.append((walk[index - 1][0], prev, end))
        legs.append((label, end, q))
        prev = q
    if not tests(n, points, prev)[2]:
        raise ValueError("the last cell fails the height test")
    return legs


def find_walk(n, points):
    """Exhaust the graph reachable from the identity for one site set."""
    m = 80 * n
    source = [(0, (m, *xyz)) for xyz in product((-1, 1), repeat=3)]
    parent = {}
    stack = []
    cache = {}

    def discover(q, previous, labels):
        if q not in cache:
            cache[q] = tests(n, points, q)
        for label in labels:
            v = (label, q)
            if cache[q][label] and v not in parent:
                parent[v] = previous
                stack.append(v)

    for _, q in source:
        discover(q, None, (0,))
    while stack:
        node = stack.pop()
        label, q = node
        if label == 1 and cache[q][2]:
            path = []
            while node is not None:
                path.append(node)
                node = parent[node]
            return path[::-1]
        for r in neighbors(q, m):
            discover(r, node, (0, 1))
    return None


def fourth_witness():
    """A 245-site walk. The two turns use different rolls of the same material."""
    rows = [
        ("#######......#######....", ".#######....#######.....",
         ".##################.....", "..################......"),
        ("#######......#######....", ".#######....#######.....",
         ".##################.....", "..################......"),
        ("#######......#######....", ".#######....#######.....",
         ".##################.....", "..###############......."),
        ("#######......#######....", ".#######....#######.....",
         ".#################......", "..###############......."),
    ]
    points = {(s, y, z) for s, y, z in sites(4) if rows[y][z][s] == "#"}
    lower = [
        (320, 1, 1, 1), (320, 319, 39, 39), (320, 319, 121, 121),
        (320, 317, 123, 119), (320, 319, 125, 119), (320, 317, 127, 117),
        (320, 319, 129, 117), (320, 315, 133, 113), (320, 317, 135, 113),
        (320, 313, 139, 109), (320, 317, 171, 119), (320, 315, 173, 121),
        (320, 317, 219, 169), (320, 265, 265, 319),
    ]
    upper = [
        (319, 267, 267, 320), (315, 319, 319, 320), (313, 319, 320, 319),
        (15, 319, 320, 21), (-121, 319, 320, 121), (-113, 315, 320, 129),
        (-115, 281, 320, 123), (-133, 267, 320, 139), (-297, 299, 320, 299),
    ]
    walk = []
    for label, knots in enumerate((lower, upper)):
        walk.append((label, knots[0]))
        for a, b in zip(knots, knots[1:]):
            if a.index(320) != b.index(320):
                walk.append((label, b))
                continue
            # Round the displacement in steps of two. Ties go away
            # from the first center, also for decreasing coordinates.
            steps = max(abs(y-x) for x, y in zip(a, b))//2
            for i in range(1, steps+1):
                q = tuple(x + (2 if y >= x else -2)*((abs(y-x)*i+steps)//(2*steps))
                          for x, y in zip(a, b))
                walk.append((label, q))
    return points, walk


def small_witness(n):
    """Two turns with an axial roll, encoded as a walk of cells."""
    if n not in (1, 2, 3, 4):
        raise ValueError("only the first four levels have built-in witnesses")
    if n == 4:
        return fourth_witness()
    points = set(sites(n))
    if n == 2:
        points -= set(product((0, 11), (0,), (0, 1)))
    if n == 3:
        rows = [range(2, 15), range(1, 16), (*range(6), *range(11, 17))]
        points = {p for p in points if p[0] in rows[p[1]]}
    m = 80 * n
    odd = range(1, m, 2)
    walk = [(0, (m, 1, 1, d)) for d in odd]
    walk.extend((0, (m, b, b, m-1)) for b in odd[1:])
    walk.extend((1, (a, m, a, m-1)) for a in reversed(odd))
    return points, walk


def coefficient(n, *, workers=1):
    """Return an optimizing site set and a walk. Use only for tiny n."""
    if n < 1:
        raise ValueError("positive grid size required")
    if n <= 4:
        points, walk = small_witness(n)
        rotation_legs(n, points, walk)
        if n == 2:
            check_second_cut()
        if n == 3:
            check_third_cut()
        if n == 4:
            check_fourth_cut(workers)
        if len(points) != (6, 44, 120, 245)[n-1]:
            raise ArithmeticError("witness and upper bound disagree")
        return points, walk
    grid = tuple(sites(n))
    for size in range(len(grid), 0, -1):
        for points in combinations(grid, size):
            if connected(points):
                walk = find_walk(n, points)
                if walk is not None:
                    rotation_legs(n, points, walk)
                    return points, walk
    raise ArithmeticError("a single site always passes")


def check_second_cut():
    source = Path(__file__).with_name("remote_grid_second.cpp")
    with TemporaryDirectory() as work:
        binary = Path(work) / "cut"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                        source, "-o", binary], check=True)
        out = subprocess.check_output([binary], text=True)
    expected = ("rotation cells 16384000\ncut cells 62728\ncandidates 84\n"
                "reachable lower cells 23260280\nA(2) <= 44\n")
    if out != expected:
        raise ArithmeticError(f"unexpected second cut\n{out}")
    return out


def _run_cuts(*options):
    source = Path(__file__).with_name("remote_grid_cuts.cpp")
    with TemporaryDirectory() as work:
        binary = Path(work) / "cuts"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                        "-pthread", source, "-o", binary], check=True)
        return subprocess.check_output([binary, *options], text=True)


def check_third_cut(direct=False):
    """Exclude 121 sites with seven sections of the lower arc."""
    out = _run_cuts("--third-direct" if direct else "--third")
    lines = out.splitlines()
    if (lines[:2] != ["level 3 target 121 cells 55296000",
                      "x y kept generated maximal remaining largest"]
            or len(lines) != 10 or lines[-2].split()[-2:] != ["0", "0"]
            or lines[-1] != "A(3) <= 120"):
        raise ArithmeticError(f"unexpected third cut\n{out}")
    return out


def check_fourth_cut(workers=1):
    """Exclude 246 sites using sections and walks. This is a long computation."""
    if type(workers) is not int or not 1 <= workers <= 8:
        raise ValueError("expected 1 through 8 workers")
    out = _run_cuts("--fourth", str(workers))
    lines = out.splitlines()
    stages = ["supported", "pair", "three", "four", "five", "six", "seven",
              "orbits", "lower", "decreasing", "increasing",
              "upper", "decreasing", "increasing"]
    if (lines[:2] != ["level 4 target 246 cells 131072000",
                      "x y kept generated maximal"]
            or [s.partition(" ")[0] for s in lines[9:-1]] != stages
            or lines[-2:] != ["increasing 0 0", "A(4) <= 245"]):
        raise ArithmeticError(f"unexpected fourth cut\n{out}")
    return out


def enclosure(n, count):
    if n <= 0 or not 0 < count <= 6 * n**3:
        raise ValueError("invalid coefficient")
    return Fraction(count, (n + 4)**3), Fraction(count, n**3)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--third", action="store_true",
                        help="also run the larger seven-section proof at level three")
    parser.add_argument("--fourth", nargs="?", const=1, type=int, choices=range(1, 9),
                        metavar="WORKERS", help="check through level four (slow, 1 to 8 workers)")
    args = parser.parse_args()
    last = 4 if args.fourth else 3 if args.third else 2
    for n in range(1, last+1):
        points, walk = coefficient(n, workers=args.fourth or 1)
        legs = rotation_legs(n, points, walk)
        lo, hi = enclosure(n, len(points))
        print(f"A({n}) = {len(points)}, {len(walk)} nodes, {len(legs)} legs,"
              f" interval [{lo}, {hi}]")

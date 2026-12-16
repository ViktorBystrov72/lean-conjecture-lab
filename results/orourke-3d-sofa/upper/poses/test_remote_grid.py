"""Independent integer audits of REMOTE_GRID.md and the small motions.

Run with python3 test_remote_grid.py. The interval audit uses degree-two
Bernstein coefficients. It tests every time of each segment without the
norm estimate in the convergence proof.
"""

from fractions import Fraction
from itertools import product
import random
import unittest
from unittest.mock import patch

import remote_grid as grid
from remote_motion import Passage


def hamilton(q, r):
    a, b, c, d = q
    e, f, g, h = r
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def matrix(q):
    """Homogeneous rotation rows and the common denominator."""
    conjugate = (q[0], -q[1], -q[2], -q[3])
    basis = ((0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    columns = [hamilton(hamilton(q, e), conjugate)[1:] for e in basis]
    return tuple(zip(*columns)), hamilton(q, conjugate)[0]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def det(r):
    (a, b, c), (d, e, f), (g, h, i) = r
    return a*(e*i-h*f) - b*(d*i-g*f) + c*(d*h-g*e)


def all_cells(m):
    for i in range(4):
        for abc in product(range(1-m, m, 2), repeat=3):
            yield (*abc[:i], m, *abc[i:])


def contains(q, p, m):
    return all(abs(a-b) <= int(abs(a) < m) for a, b in zip(q, p))


def touches(q, r, m):
    # For each sign, the sum of the half-widths suffices on each axis.
    return any(all(abs(a-s*b) <= int(abs(a) < m) + int(abs(b) < m)
                   for a, b in zip(q, r)) for s in (1, -1))


def parent(q, m):
    """Project a 2m facet center into the m lattice."""
    return tuple(m if a == 2*m else 2*((a + 2*m)//4) - m + 1 for a in q)


def triple_tests(n, points, q):
    rows, den = matrix(q)
    p = [tuple(dot(r, i) for r in rows) for i in points]
    t = (n + 2)*den
    def slab(axis):
        return all(a[axis]-b[axis] <= t for a in p for b in p)
    return (slab(2) and all(b[0]-a[0] <= t or a[1]-c[1] <= t
                            for a, b, c in product(p, repeat=3)),
            slab(0) and all(a[2]-b[2] <= t or c[1]-a[1] <= t
                            for a, b, c in product(p, repeat=3)),
            slab(1))


def flat(q):
    rows, den = matrix(q)
    return [a for row in rows for a in row] + [den]


def controls(a, b):
    """Twice the quadratic Bernstein control data for H and N on [a,b]."""
    left, right = flat(a), flat(b)
    total = flat(tuple(x+y for x, y in zip(a, b)))
    for values in ([2*x for x in left],
                   [x-y-z for x, y, z in zip(total, left, right)],
                   [2*x for x in right]):
        yield [values[i:i+3] for i in (0, 3, 6)], values[9]


def cube_control_bounds(row, points):
    """Min and max over the eight independent corners of each cube."""
    shifts = [dot(row, c) for c in product(range(2), repeat=3)]
    lo, hi = min(shifts), max(shifts)
    return [(v+lo, v+hi) for v in (dot(row, p) for p in points)]


class GridChecks(unittest.TestCase):
    def test_rotation(self):
        rng = random.Random(1729)
        for _ in range(1000):
            q = tuple(rng.randrange(-400, 401) for _ in range(4))
            p = tuple(rng.randrange(-50, 51) for _ in range(3))
            rows, den = matrix(q)
            self.assertGreater(den, 0)
            self.assertEqual(det(rows), den**3)
            self.assertEqual(grid.rotate(q, p), tuple(dot(r, p) for r in rows))
            for i, j in product(range(3), repeat=2):
                self.assertEqual(dot(rows[i], rows[j]), den**2 if i == j else 0)

    def test_entire_intersection_graph(self):
        for m in (2, 4):
            cells = tuple(all_cells(m))
            self.assertEqual(len(set(cells)), 4*m**3)
            for q in cells:
                actual = set(grid.neighbors(q, m))
                self.assertEqual(actual, {r for r in cells if touches(q, r, m)})
                for r in actual:
                    p, other = grid.joint(q, r, m)
                    self.assertTrue(contains(q, p, m) and contains(other, p, m))
                    self.assertEqual(grid.canonical(other, m), r)
                    self.assertEqual(matrix(other), matrix(r))
                    self.assertEqual(max(map(abs, p)), m)

    def test_parent_incidence(self):
        m = 4
        for q in all_cells(2*m):
            p = parent(q, m)
            self.assertEqual(grid.canonical(p, m), p)
            self.assertTrue(all(abs(a-2*b) == int(a != 2*m) for a, b in zip(q, p)))
            if contains(q, (2*m, 0, 0, 0), 2*m):
                self.assertTrue(contains(p, (m, 0, 0, 0), m))
            for r in grid.neighbors(q, 2*m):
                self.assertTrue(touches(p, parent(r, m), m))

    def test_three_point_and_parent_bounds(self):
        rng = random.Random(314159)
        seen = [set() for _ in range(3)]
        for _ in range(800):
            n = rng.randrange(1, 12)
            m = 80*n
            xyz = [rng.randrange(1-2*m, 2*m, 2) for _ in range(3)]
            xyz.insert(rng.randrange(4), 2*m)
            q = tuple(xyz)
            points = {(rng.randrange(12*n), rng.randrange(2*n), rng.randrange(2*n))
                      for _ in range(rng.randrange(1, 10))}
            test = grid.tests(2*n, points, q)
            self.assertEqual(test, triple_tests(2*n, points, q))
            coarse = {tuple(c//2 for c in i) for i in points}
            for j, (child, par) in enumerate(zip(test, grid.tests(n, coarse, parent(q, m)))):
                self.assertFalse(child and not par)
                seen[j].add(child)
        self.assertEqual(seen, [{True, False}]*3)

    def test_fourth_cut_interface(self):
        # The full run is separate. Verify dispatch and that the wrapper
        # rejects incomplete proof transcripts even after a successful exit.
        with patch.object(grid, "_run_cuts") as run:
            for bad in (0, 9, 1.5, True):
                with self.assertRaises(ValueError):
                    grid.check_fourth_cut(bad)
            run.assert_not_called()
            run.return_value = "level 4 target 246 cells 131072000\nA(4) <= 245\n"
            with self.assertRaises(ArithmeticError):
                grid.check_fourth_cut(4)
            run.assert_called_once_with("--fourth", "4")
        with patch.object(grid, "check_fourth_cut") as check:
            pts, path = grid.coefficient(4, workers=3)
            check.assert_called_once_with(3)
            self.assertEqual((len(pts), len(path)), (245, 683))

    def test_invalid_walks(self):
        self.assertTrue(grid.connected({(0, 0, 0), (1, 1, 1)}))
        self.assertFalse(grid.connected({(0, 0, 0), (2, 1, 1)}))
        pts, walk = grid.small_witness(1)
        with self.assertRaises(ValueError):
            Passage(1, pts, walk[1:])
        with self.assertRaises(ValueError):
            Passage(1, pts, walk[:1] + walk[-1:])
        with self.assertRaises(ValueError):
            Passage(1, pts, walk[:-1] + [(0, walk[-1][1])])
        with self.assertRaises(ValueError):
            Passage(1, pts, [walk[0], (1, walk[0][1])])
        # A quarter yaw fits both slabs for this selection but misses the exit.
        with self.assertRaisesRegex(ValueError, "height"):
            Passage(1, pts, walk[:40] + [(1, walk[39][1])])

    def audit_whole_passage(self, p):
        last = None
        for i, (kind, a, b) in enumerate(p.segments):
            start = p.pose(i, 0)
            if last is not None:
                self.assertEqual(start, last)
            last = p.pose(i, 1)
            # Every cube must use a common arm for all control coefficients.
            # This sufficient test is stricter than just checking its vertices.
            ok_x, ok_y, ok_z = [True]*len(p.points), [True]*len(p.points), [True]*len(p.points)
            for rows, den in controls(a, b):
                self.assertGreater(den, 0)
                unit = (p.n + 4)*den
                bounds = [cube_control_bounds(row, p.points) for row in rows]
                lo = [min(l for l, _ in axis) for axis in bounds]
                hi = [max(h for _, h in axis) for axis in bounds]
                self.assertLessEqual(hi[1]-lo[1], unit*(p.length+2))
                for j, (x, y, z) in enumerate(zip(*bounds)):
                    ok_x[j] &= hi[0]-x[0] <= unit
                    if kind in ("entry", "lower"):
                        ok_y[j] &= y[1]-lo[1] <= unit
                    else:
                        ok_y[j] &= hi[1]-y[0] <= unit
                    ok_z[j] &= z[1]-lo[2] <= unit
            if kind == "lower":
                self.assertTrue(all(ok_z) and all(x or y for x, y in zip(ok_x, ok_y)))
            elif kind == "upper":
                self.assertTrue(all(ok_x) and all(y or z for y, z in zip(ok_y, ok_z)))
            elif kind == "entry":
                self.assertTrue(all(ok_y) and all(ok_z))
                self.assertEqual(p.supports(a)[0][1] + start.translation[0], 0)
            elif kind == "exit":
                self.assertTrue(all(ok_x) and all(ok_y))
                self.assertEqual(p.supports(b)[2][0] + last.translation[2], 1)
            else:
                self.assertIn(kind, ("up", "down"))
                self.assertTrue(all(ok_x) and all(ok_z))
                self.assertEqual(a, b)

    def test_complete_motions(self):
        for n, count in ((1, 6), (2, 44), (3, 120), (4, 245)):
            pts, walk = grid.small_witness(n)
            self.assertEqual(len(pts), count)
            p = Passage(n, pts, walk)
            self.assertEqual(len(walk), 683 if n == 4 else 120*n - 1)
            self.assertEqual(len(p.segments), 1368 if n == 4 else 240*n)
            self.assertEqual(p.volume(), grid.enclosure(n, count)[0])
            self.audit_whole_passage(p)
        # The same junction may also be used to return and switch again.
        pts, walk = grid.small_witness(1)
        i = next(j for j, (label, _) in enumerate(walk) if label)
        backtrack = walk[:i+1] + walk[i-1:]
        p = Passage(1, pts, backtrack, Fraction(45, 7))
        self.assertEqual(sum(s.kind == "down" for s in p.segments), 1)
        self.audit_whole_passage(p)


if __name__ == "__main__":
    unittest.main()

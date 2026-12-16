"""Cross-check the rational timed-passage test against the literal clauses."""

from fractions import Fraction as F
from itertools import combinations, product
from math import ceil
import random
import unittest

if __package__:
    from . import remote_timed as t
    from .test_remote_gap import matrix
else:
    import remote_timed as t
    from test_remote_gap import matrix


def literal(n, M, a, sample, p):
    q, b = sample
    norm = sum(x*x for x in q)
    x, y, z = (F(sum(c*(2*i+1) for c, i in zip(row, p)), n*norm)+F(u, n)
               for row, u in zip(matrix(q), b))
    e = F(5, n)
    room = (x <= 1+e and -e <= y <= M+2+e and -e <= z
            and (x >= -e or y <= 1+e) and (z <= 1+e or y >= M+1-e))
    entry = x <= e and x <= 1+e and -e <= y <= 1+e and -e <= z <= 1+e
    end = -e <= x <= 1+e and M+1-e <= y <= M+2+e and z >= -e
    return room and (a != 0 or entry) and (a != n or end)


def slow_slopes(n, poses):
    rows = []
    for q, b in poses:
        norm = sum(x*x for x in q)
        rows.append([F(c, norm) for row in matrix(q) for c in row] + [F(x, n) for x in b])
    return tuple(max(0, max(ceil((abs(x-y)-F(1, j+1)-F(4, n))*F(n, b-a))
                            for a, b in combinations(range(n+1), 2)
                            for x, y in zip(rows[a], rows[b]))) for j in range(n))


def random_pose(rng, n):
    m = 80*n
    q = [rng.randrange(1-m, m, 2) for _ in range(3)]
    q.insert(rng.randrange(4), rng.choice((-m, m)))
    return tuple(q), tuple(rng.randint(-2*n, 2*n) for _ in range(3))


class TimedTests(unittest.TestCase):
    def test_walls(self):
        rng = random.Random(278104)
        cases = set()
        for _ in range(1500):
            n = rng.randint(2, 15)
            a = rng.choice((0, rng.randrange(1, n), n))
            M = F(rng.randint(1, 45), rng.randint(1, 29))
            pose = random_pose(rng, n)
            p = (rng.randrange(6*n), rng.randrange(n), rng.randrange(n))
            actual = t.keep(n, M, a, *pose)(p)
            cases.add((a == 0, a == n, actual))
            self.assertEqual(actual, literal(n, M, a, pose, p))
        self.assertEqual(len(cases), 6)

    def test_lines_partition(self):
        self.assertEqual(set(t.STEPS), set(product((-1, 0, 1), repeat=3)) - {(0, 0, 0)})
        for n in (1, 2, 5):
            box = set(t.grid.sites(n))
            for k in t.STEPS:
                cells = []
                for p, end in t.lines(n, k):
                    cells.extend(tuple(x+h*d for x, d in zip(p, k)) for h in range(end+1))
                    for h in (-1, end+1):
                        self.assertNotIn(tuple(x+h*d for x, d in zip(p, k)), box)
                self.assertEqual(len(cells), len(box))
                self.assertEqual(set(cells), box)
                count, contains, points = t.sections(n, k, [])
                self.assertEqual(count, len(box))
                self.assertEqual(set(points()), box)
                self.assertTrue(all(contains(p) for p in box))
                self.assertFalse(contains((6*n, 0, 0)))

    def test_direction(self):
        # Include exact right angles and rotations with many zero entries.
        for q in product(range(-2, 3), repeat=4):
            if not any(q):
                continue
            x, y, z = t.grid.rotate(q, t.direction(q))
            self.assertGreater(min(x, -y, z), 0)
            norm = sum(c*c for c in q)
            self.assertTrue(any(6*min(x, -y, z) > norm
                                for x, y, z in (t.grid.rotate(q, k) for k in t.STEPS)))
        with self.assertRaises(ValueError):
            t.direction((0, 0, 0, 0))
        with self.assertRaises(ValueError):
            t.interval(2, 4, 1, (1, 0, 0, 0), (0, 0, 0), (1, 0, 0))

    def test_sections(self):
        rng = random.Random(69231)
        for _ in range(100):
            n = rng.randint(1, 4)
            M = F(rng.randint(1, 50), rng.randint(1, 13))
            q, b = random_pose(rng, n)
            k = t.direction(q)
            a = rng.randint(0, n)
            bounds = t.interval(n, M, a, q, b, k)
            count, contains, points = t.sections(n, k, [bounds])
            expected = {p for p in t.grid.sites(n) if literal(n, M, a, (q, b), p)}
            self.assertEqual(count, len(expected))
            self.assertEqual(set(points()), expected)
            self.assertEqual({p for p in t.grid.sites(n) if contains(p)}, expected)
            # Check the unclipped interval on both sides of each cut.
            p = tuple(rng.randint(-3*n, 3*n) for _ in range(3))
            lo, hi = bounds(p)
            for h in (lo-1, lo, hi, hi+1):
                point = tuple(x+h*d for x, d in zip(p, k))
                self.assertEqual(lo <= h <= hi, literal(n, M, a, (q, b), point))

    def test_mask(self):
        rng = random.Random(893257)
        for n in range(1, 6):
            for _ in range(16):
                M = F(rng.randint(1, 17), rng.randint(1, 13))
                poses = [random_pose(rng, n) for _ in range(n+1)]
                expected = t.pointwise_mask(n, M, poses)
                self.assertEqual(t.mask(n, M, poses), expected)
                flipped = [(tuple(-x for x in q), b) for q, b in poses]
                self.assertEqual(t.mask(n, M, flipped), expected)
            poses = t.cube(n, 4)
            self.assertEqual(t.mask(n, F(4), poses), t.pointwise_mask(n, F(4), poses))

    def test_slopes(self):
        rng = random.Random(1182)
        for n in range(1, 12):
            poses = [random_pose(rng, n) for _ in range(n+1)]
            self.assertEqual(t.slopes(n, poses), slow_slopes(n, poses))
            flipped = [(tuple(-x for x in q) if i % 2 else q, b)
                       for i, (q, b) in enumerate(poses)]
            self.assertEqual(t.table(n, 2, poses), t.table(n, 2, flipped))

    def test_components(self):
        sites = [(0, 0, 0), (1, 1, 1), (2, 1, 0), (2, 1, 2), (5, 1, 0), (5, 2, 1)]
        for flags in product((0, 1), repeat=len(sites)):
            points = [p for p, f in zip(sites, flags) if f]
            best = t.largest(points)
            self.assertTrue(best <= set(points))
            self.assertTrue(not points or t.grid.connected(best))
            self.assertFalse(any(t.grid.connected(s) for s in combinations(points, len(best)+1)))
        self.assertEqual(t.largest(sites[:2]+sites[-2:]), set(sites[:2]))

    def test_exact_thresholds(self):
        # The level-one tolerance can accept a stationary table.
        sample = ((80, 1, 1, 1), (-6, 0, 0))
        self.assertTrue(t.passes(1, 4, 48, 6, [0], [sample]*2))
        self.assertFalse(t.passes(1, 4, 48+F(1, 10**30), 6, [0], [sample]*2))
        self.assertFalse(t.passes(1, 20, 0, 6, [0], [sample]*2))
        start = ((160, 1, 1, 1), (-19, 0, 0))
        end = ((160, 1, -159, 1), (0, 6, 0))
        poses = [start, start, end]
        self.assertTrue(t.passes(2, 4, 48, 10, [13, 14], poses))
        self.assertFalse(t.passes(2, 4, 0, 10, [13, 13], poses))
        self.assertFalse(t.passes(2, 4, 0, 10, [12, 14], poses))

    def test_cube(self):
        for n, count in [(4, 74), (8, 280), (16, 1166)]:
            poses = t.cube(n, 4)
            component = t.carve(n, 4, 5, [6]*n, poses)
            self.assertEqual(len(component), count)
            self.assertTrue(set(product(range(n//2), repeat=3)) <= component)
            if n >= 8:
                self.assertFalse(t.passes(n, 4, 1, 5, [5]*n, poses))
        n = 4
        poses = t.cube(n, 4)
        self.assertEqual(t.mask(n, F(4), poses), {p for p in t.grid.sites(n)
            if all(literal(n, F(4), a, pose, p) for a, pose in enumerate(poses))})

    def test_projection(self):
        rng = random.Random(882765)
        for n in range(1, 8):
            fine = [random_pose(rng, 2*n) for _ in range(2*n+1)]
            coarse = t.table(n, 2, t.parent(n, 2, fine))
            self.assertTrue(all(a <= b for a, b in zip(t.slopes(n, coarse), t.slopes(2*n, fine))))
            for a in range(n+1):
                test = t.keep(n, F(11, 3), a, *coarse[a])
                parent_test = t.keep(2*n, F(11, 3), 2*a, *fine[2*a])
                for i in t.grid.sites(2*n):
                    if parent_test(i):
                        self.assertTrue(test(tuple(x//2 for x in i)))
        for n in (2, 3, 5):
            fine = t.cube(2*n, 4)
            coarse = t.parent(n, 5, fine)
            points = t.carve(2*n, 4, 5, [6]*(2*n), fine)
            self.assertLessEqual(len(points), 8*len(t.carve(n, 4, 5, [6]*n, coarse)))

    def test_bad_inputs(self):
        poses = t.cube(2, 4)
        for bad in (poses[:-1], poses+poses[:1],
                    [((161, 1, 1, 1), (0, 0, 0))]*3,
                    [((160, 1, 1, 1.0), (0, 0, 0))]*3,
                    [((160, 1, 1, 1), (0, 0, 11))]*3,
                    [((160, 1, 1, 1), (0, 0))]*3):
            with self.assertRaises(ValueError):
                t.carve(2, 4, 5, [6, 6], bad)
        for D in ([-1, 0], [1.0, 0], [2], [2, 2, 2]):
            with self.assertRaises(ValueError):
                t.carve(2, 4, 5, D, poses)
        for M, v, R in [(4.0, 1, 5), (4, 1.0, 5), (4, 0, -1), (0, 1, 5)]:
            with self.assertRaises(ValueError):
                t.passes(2, M, v, R, [6, 6], poses)


if __name__ == "__main__":
    unittest.main()

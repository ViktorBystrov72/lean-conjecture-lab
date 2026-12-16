"""Independent integer and whole-leg checks for the variable-gap graph."""
from fractions import Fraction as F
from itertools import product
import random
import unittest

if __package__:
    from . import remote_gap as g
else:
    import remote_gap as g


def matrix(q):
    """Direct integer formula, independent of the vector product in remote_grid."""
    a, b, c, d = q
    return ((a*a+b*b-c*c-d*d, 2*(b*c-a*d), 2*(b*d+a*c)),
            (2*(b*c+a*d), a*a-b*b+c*c-d*d, 2*(c*d-a*b)),
            (2*(b*d-a*c), 2*(c*d+a*b), a*a-b*b-c*c+d*d))


def literal(n, M, points, q):
    """Literal ordered pairs, triples and quadruples in RemoteRationalCells."""
    norm = sum(a*a for a in q)
    W = (n+8)*norm
    rows = matrix(q)
    p = [tuple(2*sum(a*b for a, b in zip(row, v)) for row in rows) for v in points]
    for a, b in product(p, repeat=2):
        if a[1]-b[1] > ((M+2)*n+8)*norm:
            return False
        for c in p:
            if a[1]-b[1] > W and (c[0]-a[0] > W or b[2]-c[2] > W):
                return False
            for d in p:
                if c[0]-a[0] > W and b[2]-d[2] > W and b[1]-a[1] < (M*n-8)*norm:
                    return False
    return True


def whole_leg(A, B, n, L):
    """Bound the affine wall tests over a whole leg, including whole cubes.

    After multiplication by |q|², all coordinates have degree at most
    two in time and are affine in the material point. Take the three
    Bernstein coefficients in time before taking spatial extrema.
    """
    (q, x), (r, y) = A, B
    if q != r and x != y:
        raise AssertionError("a leg changed both rotation and translation")
    if sum(a*b for a, b in zip(q, r)) <= 0:
        raise AssertionError("possible zero quaternion")
    def rows(t):
        a = tuple((1-t)*u+t*v for u, v in zip(q, r))
        b = tuple((1-t)*u+t*v for u, v in zip(x, y))
        scale = sum(u*u for u in a)
        return [(*row, (n+16)*scale*v, (n+16)*scale) for row, v in zip(matrix(a), b)]
    left, mid, right = rows(0), rows(F(1, 2)), rows(1)
    center = [tuple(2*b-F(a+c, 2) for a, b, c in zip(*triple))
              for triple in zip(left, mid, right)]
    data = []
    for coeff in (left, center, right):
        block = []
        for a, b, c, d, scale in coeff:
            if scale <= 0:
                raise AssertionError("nonpositive homogeneous weight")
            s = abs(a)+abs(b)+abs(c)
            block.append((a, b, c, d-s, d+s, scale))
        data.append(block)

    def cover(p):
        u, v, w = (2*i+1 for i in p)
        low, high = [None]*3, [None]*3
        for block in data:
            for i, (a, b, c, d, e, scale) in enumerate(block):
                h = a*u+b*v+c*w
                l, r = F(h+d, scale), F(h+e, scale)
                low[i] = l if low[i] is None else min(l, low[i])
                high[i] = r if high[i] is None else max(r, high[i])
        x, y, z = low
        X, Y, Z = high
        legal = (X <= 1 and 0 <= y and Y <= L+2 and 0 <= z
                 and (x >= 0 or Y <= 1) and (Z <= 1 or y >= L+1))
        return legal, X <= 0 and Y <= 1 and Z <= 1, x >= 0 and y >= L+1

    return cover


class GapGraph(unittest.TestCase):
    def test_literal_four_sites(self):
        rng = random.Random(274906)
        outcomes = set()
        for _ in range(600):
            n = rng.randint(1, 30)
            M = F(rng.randint(1, 61), rng.randint(1, 20))
            q = tuple(rng.randint(1, 80*n)*2-80*n-1 for _ in range(3))+(80*n,)
            points = [(rng.randrange(6*n), rng.randrange(n), rng.randrange(n))
                      for _ in range(rng.randint(1, 6))]
            b = g.bounds(n, points, q)
            ok = b is not None and b.allows(M)
            outcomes.add(ok)
            self.assertEqual(ok, literal(n, M, points, q))
            self.assertEqual(b, g.bounds(n, points, tuple(-x for x in q)))
        self.assertEqual(outcomes, {True, False})

    def test_exact_interval(self):
        points = [(0, 0, 0), (36, 0, 0)]
        q = (2, 0, -1, 1)
        b = g.bounds(10, points, q)
        self.assertEqual((b.least, b.greatest), (F(2), F(28, 5)))
        for M in (b.least, b.greatest, (b.least+b.greatest)/2):
            self.assertTrue(literal(10, M, points, q))
            self.assertTrue(b.allows(M))
        for M in (b.least-F(1, 10**20), b.greatest+F(1, 10**20)):
            self.assertFalse(b.allows(M))
            self.assertFalse(literal(10, M, points, q))
        # A width exactly equal to the threshold creates no protrusion.
        b = g.bounds(10, [(0, 0, 0), (9, 0, 9)], (1, 0, 0, 0))
        self.assertTrue(b.initial and b.final)
        self.assertIsNone(b.greatest)

    def test_all_gaps_at_first_levels(self):
        for n, M, least, greatest in [
            (1, 4, F(0), None),
            (2, 3, F(0), F(96489, 31843)),
            (2, 4, F(128441, 49755), F(80105, 11681)),
            (2, 6, F(238757, 47211), None),
        ]:
            points, walk = g.coefficient(n, M)
            self.assertEqual(len(points), 6*n**3)
            tests = [g.bounds(n, points, q) for q in walk]
            self.assertEqual(max(t.least for t in tests), least)
            self.assertEqual(min((t.greatest for t in tests if t.greatest is not None),
                                 default=None), greatest)

    def test_search_and_errors(self):
        points = list(g.grid.sites(1))
        walk = g.find_walk(1, 4, points)
        self.assertTrue(g.check_walk(1, 4, points, walk))
        small = g.full_walk(1, 4)
        for path in ([], small[:1], small[1:], [small[0], small[-1]], [(0, 0, 0, 0)]):
            with self.assertRaises(ValueError):
                g.check_walk(1, 4, points, path)
        for bad in ([], [(1, 0, 0), (3, 0, 0)], [(6, 0, 0)]):
            with self.assertRaises(ValueError):
                g.check_walk(1, 4, bad, small)
        with self.assertRaises(ValueError):
            g.decode(1, 16, points, small)
        for M in (0, -1, 4.0):
            with self.assertRaises(ValueError):
                g.coefficient(1, M)

    def test_entire_motion(self):
        for n, M in [(1, 21), (2, 9)]:
            points, walk = g.coefficient(n, M)
            L, volume, steps = g.decode(n, M, points, walk)
            self.assertEqual(L, F((M+1)*n, n+16)-1)
            self.assertEqual(volume, F(48*n**3, (n+16)**3))
            for a, b in zip(steps, steps[1:]):
                check = whole_leg(a, b, n, L)
                self.assertTrue(all(check(p)[0] for p in points))
            for pose, test in [(steps[0], 1), (steps[-1], 2)]:
                check = whole_leg(pose, pose, n, L)
                self.assertTrue(all(check(p)[test] for p in points))

    def test_lookup(self):
        self.assertEqual(g.enclosures(2, 4), (F(48, 9**6), F(48)))
        self.assertEqual(g.table(2), [F(9), F(6), F(0)])
        # The last passing index matters even after a failed test.
        row = [F(9), *([F(0)]*19), F(1), *([F(0)]*4)]
        self.assertEqual(g.cutoff_interval(row, 1), (F(4, 24), F(21, 24)))
        self.assertEqual(g.cutoff_interval(row, 10), (F(0), F(1, 24)))
        self.assertEqual(g.clearance_interval(row, 4, 125), (F(-19, 12), F(3, 16)))


if __name__ == "__main__":
    unittest.main()

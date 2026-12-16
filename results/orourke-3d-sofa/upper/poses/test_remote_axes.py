"""Checks for coordinate shadows and their effect on both grid problems."""

from itertools import combinations, product
from random import Random
import unittest

import remote_axes as axes
import remote_gap as gap
import remote_grid as grid


def direct(n, points):
    def reaches(p, i, sign):
        return any(sign*(q[i]-p[i]) >= 0 and all(q[j] == p[j] for j in range(3) if j != i)
                   for q in points)
    return {p for p in grid.sites(n) if all(
        reaches(p, i, sign) for i in range(3) for sign in (-1, 1))}


class AxesChecks(unittest.TestCase):
    def test_count_and_range(self):
        for n in (1, 2, 4, 11):
            expected = (1+3*n*(6*n+1))**(n*n)*(1+n*(n+1)//2)**(12*n*n)
            self.assertEqual(axes.code_count(n), expected)
            self.assertEqual(axes.decode(n, 0), set())
            full = set(grid.sites(n))
            self.assertEqual(axes.decode(n, axes.encode(n, full)), full)
            self.assertEqual(axes.encode(n, []), 0)
            self.assertTrue(axes.decode(n, expected-1) <= full)
            for word in (-1, expected, 1.5):
                with self.assertRaises(ValueError):
                    axes.decode(n, word)
        for n in (0, -1, 0.5):
            with self.assertRaises(ValueError):
                axes.code_count(n)
        for p in ((-1, 0, 0), (12, 1, 1), (1, 1.5, 1), (0, 1)):
            with self.assertRaises(ValueError):
                axes.encode(2, [p])

    def test_reconstruction(self):
        sites = tuple(grid.sites(1))
        for size in range(7):
            for pts in combinations(sites, size):
                self.assertEqual(axes.decode(1, axes.encode(1, pts)), set(pts))
        rng = Random(580171)
        for n in (2, 3, 4):
            sites = tuple(grid.sites(n))
            for _ in range(8):
                pts = set(rng.sample(sites, rng.randrange(1, len(sites))))
                word = axes.encode(n, pts)
                hull = axes.decode(n, word)
                self.assertTrue(pts <= hull)
                self.assertEqual(hull, direct(n, pts))
                self.assertEqual(word, axes.encode(n, hull))
        for n in range(1, 5):
            pts, _ = grid.small_witness(n)
            self.assertEqual(axes.decode(n, axes.encode(n, pts)), pts)

    def test_poses(self):
        # All six rays from the center meet the set, every other point misses a line.
        n = 4
        pts = {p for p in product(range(3), repeat=3) if p.count(1) == 2}
        hull = axes.decode(n, axes.encode(n, pts))
        self.assertEqual(hull, pts | {(1, 1, 1)})
        for q in product(range(-3, 4), repeat=4):
            if any(q):
                self.assertEqual(grid.tests(n, pts, q), grid.tests(n, hull, q))
                self.assertEqual(gap.extrema(n, pts, q), gap.extrema(n, hull, q))

    def test_nontrivial_wall_costs(self):
        rng = Random(71809)
        for n in (3, 4, 6):
            sites = tuple(grid.sites(n))
            for _ in range(8):
                pts = set(rng.sample(sites, len(sites)//2))
                hull = axes.decode(n, axes.encode(n, pts))
                for _ in range(40):
                    q = tuple(rng.randrange(-25, 26) for _ in range(4))
                    if any(q):
                        self.assertEqual(grid.tests(n, pts, q), grid.tests(n, hull, q))
                        self.assertEqual(gap.extrema(n, pts, q), gap.extrema(n, hull, q))


if __name__ == "__main__":
    unittest.main()

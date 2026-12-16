"""Independent checks for both height encodings and their directional margins."""

from itertools import product
from random import Random
import unittest

import remote_grid as grid
import remote_heights as heights
import remote_gap as gap


def sees(p, points, k, slope=3):
    """Test the cone definition directly, without building any height map."""
    axis = next(i for i in (1, 2, 0) if k[i])
    for q in points:
        d = [b-a for a, b in zip(p, q)]
        t = k[axis] * d[axis]
        if slope*sum(abs(a-t*b) for a, b in zip(d, k)) <= t:
            return True
    return False


class HeightChecks(unittest.TestCase):
    def test_rectangles(self):
        for n in (1, 2, 3, 4, 8, 23):
            charts = list(heights.charts(n))
            self.assertEqual(len(charts), 26)
            count, words = 0, 1
            for chart in charts:
                path = list(chart.snake())
                self.assertEqual(len(set(path)), len(chart.rows)*len(chart.columns))
                self.assertTrue(all(abs(a-c)+abs(b-d) == 1
                                    for (a, b), (c, d) in zip(path, path[1:])))
                words *= (39*n+1)*7**(len(path)-1)
                count += len(path)
            self.assertEqual(count, 242*n*n-104*n+8)
            self.assertEqual(words, heights.code_count(n))

    def test_face_charts(self):
        for n in (1, 2, 3, 8, 10, 11, 32):
            charts = list(heights.charts(n, faces=True))
            self.assertEqual({c.direction for c in charts}, {
                k for k in product((-1, 0, 1), repeat=3) if sum(map(abs, k)) == 2})
            cells = 0
            for chart in charts:
                self.assertIn(chart.height_axis, (1, 2))
                path = list(chart.snake())
                self.assertEqual(len(path), len(set(path)))
                self.assertTrue(all(abs(a-c)+abs(b-d) == 1
                                    for (a, b), (c, d) in zip(path, path[1:])))
                cells += len(path)
            self.assertEqual(cells, 104*n*n-32*n)
            count = heights.code_count(n, faces=True)
            self.assertEqual(count, (n+1)**12 * min(n+1, 11)**(cells-12))
            self.assertLess(count, heights.code_count(n))
        for n in (1, 2, 3, 10, 11):
            count = heights.code_count(n, faces=True)
            self.assertFalse(heights.decode(n, 0, faces=True))
            self.assertEqual(heights.decode(n, count-1, faces=True), set(grid.sites(n)))
            with self.assertRaises(ValueError):
                heights.decode(n, count, faces=True)

    def test_compact_code(self):
        rng = Random(829146)
        for n in (1, 2, 4, 6, 11, 13):
            sites = list(grid.sites(n))
            charts = list(heights.charts(n, faces=True))
            for size in (1, min(len(sites), 12)):
                pts = set(rng.sample(sites, size))
                code = heights.encode(n, pts, faces=True)
                hull = heights.decode(n, code, faces=True)
                self.assertTrue(pts <= hull)
                self.assertEqual(code, heights.encode(n, hull, faces=True))
                direct = {p for p in sites if all(
                    sees(p, pts, c.direction, 5) for c in charts)}
                self.assertEqual(hull, direct)
        for n in (1, 2, 3, 4):
            pts, _ = grid.small_witness(n)
            code = heights.encode(n, pts, faces=True)
            base = 1+6*n**3*heights.code_count(n, faces=True)
            term = heights.weight(n, code, lambda s: s == pts, faces=True)
            self.assertEqual(term, len(pts)*base**len(pts))

    def test_face_margin(self):
        # 2*min(a.k,b.k) >= sqrt(2)-1, squared with an explicit sign guard.
        steps = [chart.direction for chart in heights.charts(1, faces=True)]
        for q in product(range(-3, 4), repeat=4):
            if any(q):
                den = sum(a*a for a in q)
                best = max(min(grid.rotate(q, k)[:2]) for k in steps)
                self.assertGreater(best, 0)
                self.assertGreaterEqual((2*best+den)**2, 2*den**2)

    def test_face_masks_keep_costs(self):
        # The open central cube is filled, including its diagonal center.
        n = 6
        full = set(product(range(n), repeat=3))
        pts = full - set(product(range(1, n-1), repeat=3))
        code = heights.encode(n, pts, faces=True)
        hull = heights.decode(n, code, faces=True)
        self.assertEqual(full, hull)
        for q in product(range(-2, 3), repeat=4):
            if any(q):
                self.assertEqual(grid.tests(n, pts, q), grid.tests(n, hull, q))
                self.assertEqual(gap.extrema(n, pts, q), gap.extrema(n, hull, q))

    def test_hull_formula(self):
        rng = Random(12345)
        for n in (1, 2, 3, 4):
            sites = list(grid.sites(n))
            for _ in range(6):
                points = set(rng.sample(sites, rng.randrange(1, len(sites))))
                code = heights.encode(n, points)
                hull = heights.decode(n, code)
                self.assertTrue(points <= hull)
                self.assertEqual(code, heights.encode(n, hull))
                direct = {p for p in sites if p in points or all(
                    sees(p, points, k) for k in product((-1, 0, 1), repeat=3) if any(k))}
                self.assertEqual(hull, direct)
                for chart in heights.charts(n):
                    slow = [chart.coordinates(p) for p in points]
                    table = heights.height_map(chart, points)
                    for x, y in chart.snake():
                        expected = max(h-3*(abs(a-x)+abs(b-y)) for h, a, b in slow)
                        self.assertEqual(table[x, y], expected)

    def test_fill_and_all_pose_costs(self):
        n = 4
        points = set(product(range(4), repeat=3)) - set(product((1, 2), repeat=3))
        result = heights.decode(n, heights.encode(n, points))
        self.assertEqual(result, set(product(range(4), repeat=3)))

        def costs(q, material):
            x, y, z = zip(*(grid.rotate(q, p) for p in material))
            x0, x1 = min(x), max(x)
            y0, y1 = min(y), max(y)
            z0, z1 = min(z), max(z)
            return (x0, x1, y0, y1, z0, z1,
                    max(min(x1-a, b-y0) for a, b in zip(x, y)),
                    max(min(c-z0, y1-b) for b, c in zip(y, z)))
        for q in product(range(-2, 3), repeat=4):
            if any(q):
                self.assertEqual(costs(q, points), costs(q, result))

    def test_weight_and_carry(self):
        for n, size in ((1, 6), (2, 44), (3, 120), (4, 245)):
            points, walk = grid.small_witness(n)
            grid.rotation_legs(n, points, walk)
            code = heights.encode(n, points)
            words = heights.code_count(n)
            base = 1 + 6*n**3*words
            value = heights.weight(n, code, lambda s: s == points)
            self.assertEqual(value, size*base**size)
            self.assertEqual(heights.leading_power(words*value, base), size)
            self.assertEqual(heights.weight(n, code, lambda s: False), 0)
            self.assertFalse(heights.decode(n, 0))
            self.assertEqual(heights.decode(n, words-1), set(grid.sites(n)))
        # Outside a given component only its own root choices count.
        pts = {(0, 0, 0), (1, 0, 0), (4, 0, 0)}
        code = heights.encode(1, pts)
        base = 1 + 6*heights.code_count(1)
        self.assertEqual(heights.weight(1, code, lambda _: True), 2*base**2 + base)

    def test_orientation_cover(self):
        """Integer-scaled orthogonal rows in all small quaternion frames."""
        for q in product(range(-4, 5), repeat=4):
            if not any(q):
                continue
            den = sum(a*a for a in q)
            rows = list(zip(*(grid.rotate(q, p) for p in ((1, 0, 0), (0, 1, 0), (0, 0, 1)))))
            a, b = rows[:2]
            order = sorted(range(3), key=lambda i: abs(a[i]+b[i]), reverse=True)
            k = [0, 0, 0]
            passed = False
            for i, (num, scale) in zip(order, ((13, 10), (43, 25), (103, 50))):
                k[i] = 1 if a[i]+b[i] >= 0 else -1
                da, db = [sum(c*d for c, d in zip(row, k)) for row in (a, b)]
                if scale*(da+db) > num*den:
                    self.assertGreater(3*min(da, db), den)
                    passed = True
            self.assertTrue(passed)


if __name__ == "__main__":
    unittest.main()

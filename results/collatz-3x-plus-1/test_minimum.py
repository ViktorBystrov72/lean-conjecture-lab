"""Cross-check the minimum images by shortcuts and by inverse costs."""

import unittest

from test_linear_scan import direct_image, shortest
from verify_linear_scan import grow
from verify_minimum import Minimum, jumps, minima


class MinimumTests(unittest.TestCase):
    def test_all_sources(self):
        for limit in (1, 2, 3, 7, 10, 23, 24, 28, 29, 32, 81, 512):
            expected = []
            for d in range(51):
                best = min(
                    (Minimum(direct_image(x, d), x) for x in range(1, limit)),
                    default=None,
                )
                if best is not None and best.image < limit * 3**d:
                    self.assertEqual(len(expected), d)
                    expected.append(best)
            for batch in (1, 7, 128, 1024):
                self.assertEqual(minima(limit, 50, batch), expected)

    def test_inverse_minimum(self):
        rows = minima(32, 10)
        for d in range(1, 11):
            z = min(y << shortest(d, y) for y in range(1, 3**d, 2) if y % 3)
            self.assertEqual(rows[d].image, z)

    def test_exact_cutoffs(self):
        self.assertEqual(minima(2, 0), [Minimum(1, 1)])
        self.assertEqual(len(minima(23, 11)), 11)
        self.assertEqual(minima(24, 11)[11], Minimum(1 << 22, 1))
        self.assertEqual(len(minima(28, 12)), 12)
        self.assertEqual(minima(29, 12)[12], Minimum(233 << 16, 27))

    def test_transitions(self):
        rows = minima(1 << 13, 100)
        self.assertEqual(jumps(rows), [11, 49, 54, 62, 68, 76, 79, 88])
        for v, w in zip(rows, rows[1:]):
            self.assertLess(3 * v.image, w.image)
            self.assertLessEqual(w.image, grow(v.image))
            self.assertEqual(v.time <= w.time, w.image == grow(v.image))
            if w.time < v.time:
                r = v.time - w.time
                self.assertLess((3 * v.target) << r, w.target)
                self.assertLess(w.target, (3 * v.target + 1) << r)

    def test_reversal(self):
        self.assertEqual(direct_image(3542887, 212), 7 << 355)
        self.assertEqual(direct_image(3732423, 212), 7381 << 345)
        self.assertEqual(direct_image(3542887, 213), 176 << 352)
        self.assertEqual(direct_image(3732423, 213), 173 << 352)

    def test_global_reversal(self):
        rows = minima(1 << 22, 213)
        self.assertEqual(rows[212:], [Minimum(7 << 355, 3542887), Minimum(173 << 352, 3732423)])
        changes = jumps(rows)
        self.assertEqual(len(changes), 22)
        self.assertEqual([d for d in changes if rows[d].target != 1], [212])

    def test_bounds(self):
        for args in ((0, 2), (-1, 1), (2, -1), (1, 0, 0), (1, 1, -1)):
            with self.assertRaises(ValueError):
                minima(*args)


if __name__ == "__main__":
    unittest.main()

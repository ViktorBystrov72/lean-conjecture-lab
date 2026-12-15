"""Independent checks of the inverse cut, its clock and the diagonal test."""

from fractions import Fraction
import unittest

from verify_dyadic import minimum, rows
from verify_increments import (changes, competitor, correction, first_drop,
                               increment, passes, read, retained, window_check)


def forward(x, t):
    d = 0
    for _ in range(t):
        if x % 2:
            x = 3*x+1
            d += 1
        x //= 2
    return x, d


def reference(k, d, z, a, b):
    for t in range(k+1):
        for x in range(1, (a << t)//b+1):
            if b*x < a << t and forward(x, t) == (z, d):
                return True
    return False


class IncrementTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = list(rows(8))

    def test_competitor(self):
        for k in range(7):
            for d in range(k+2):
                for z in range(1, 10):
                    for a, b in [(0, 1), (1, 3), (2, 1), (7, 4)]:
                        p = competitor(k, d, z, a, b)
                        self.assertEqual(p is not None, reference(k, d, z, a, b))
                        if p is not None:
                            self.assertLessEqual(p.time, k)
                            self.assertLess(p.source*b, a << p.time)
                            self.assertEqual(forward(*p), (z, d))

    def test_exact_cut(self):
        for d, row in enumerate(self.data):
            for x in range(1, 151, 2):
                t, z = read(x, d)
                self.assertEqual(forward(x, t), (z, d))
                self.assertEqual(retained(x, d), minimum(x, d, row) == x)

    def test_plateau(self):
        self.assertTrue(all(not retained(x, 6) for x in range(3, 27, 2)))
        self.assertTrue(retained(9, 5) and retained(7, 4))
        self.assertEqual(first_drop(27, 40), 40)
        self.assertEqual(first_drop(41, 40), 39)
        self.assertIsNone(first_drop(27, 39))
        self.assertIsNone(first_drop(41, 38))
        self.assertIsNone(first_drop(1, 12))

    def test_partners(self):
        for x, d, t, y, s in [(27, 40, 66, 3569835538891, 103),
                              (41, 39, 65, 5354753308337, 102)]:
            self.assertEqual(forward(x, t), (5, d))
            self.assertEqual(forward(y, s), (5, d))
            self.assertLess(y << t, x << s)
            self.assertEqual(read(x, d), (t, 5))

    def test_clocks(self):
        for d in range(1, 8):
            old, new = self.data[d-1:d+1]
            for v, e in new.items():
                z = v if v % 2 else v+3**d
                f = old[z % 3**(d-1)]
                r = increment(d, z, old, new)
                delta = correction(d, z, new)-correction(d-1, z, old)
                self.assertEqual(delta, r*Fraction(3**(d-1), 1 << e.time))
                self.assertEqual(r, increment(d, z+2*3**d, old, new))
                a = e.time-f.time
                self.assertEqual(r < 0, a >= 4)
                self.assertEqual(r == 0, a == 0)
                self.assertEqual(0 < r < 1, a < 0)
                self.assertEqual(r == 1, a in (1, 2))
                if r <= 0:
                    self.assertEqual(f.source(d-1, z) % 3, 0)

    def test_means(self):
        lines = list(changes(8))
        for line in lines:
            d = line.depth
            self.assertEqual(sum(line[-4:]), len(self.data[d]))
            direct = sum(correction(d, v, self.data[d]) for v in self.data[d])
            self.assertEqual(line.average, direct / (3**d))
        for a, b in zip(lines, lines[1:]):
            self.assertGreater(b.density, 3*a.density/4)
            self.assertLess(b.density, a.density)
            self.assertGreaterEqual(b.average-a.average, 3*a.density/16)
            self.assertLessEqual(b.average-a.average, b.density/3)
            self.assertLessEqual(b.variation, b.density/3 + a.density/16)
            self.assertGreaterEqual(b.variation, b.average-a.average)

    def test_diagonal(self):
        for z in range(1, 9):
            share = correction(z, z, self.data[z])/z if z % 3 else Fraction()
            self.assertTrue(passes(z, share.numerator, share.denominator))
            if share:
                self.assertFalse(passes(z, share.numerator-1, share.denominator))
            self.assertEqual(passes(z, 3, 7), share <= Fraction(3, 7))

    def test_window(self):
        for m in range(6):
            for bound in range(6):
                expected = m <= bound
                for z in range(bound+1, (3*bound+1)//2+1):
                    if z % 3 == 2:
                        expected &= correction(z, z, self.data[z])*(32*m+1) <= z
                self.assertEqual(window_check(m, bound), expected)

    def test_invalid(self):
        for f, args in [(retained, (2, 1)), (read, (1, -1)), (passes, (1, 2, 1)),
                        (passes, (0, 1, 2)), (window_check, (-1, 1)),
                        (competitor, (1, 1, 1, 1, 0)),
                        (increment, (1, 2, {}, {})), (first_drop, (0, 5))]:
            with self.assertRaises(ValueError):
                f(*args)


if __name__ == "__main__":
    unittest.main()

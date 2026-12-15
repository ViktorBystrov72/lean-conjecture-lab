"""Cross-check the inverse calculation against integer paths and binary periods."""

from collections import Counter
from fractions import Fraction
import unittest

from verify_dyadic import (advance, density, minimum, rows, stats, table,
                           widths, window)
from verify_spectrum import preimages


def image(x, d):
    """Restore the factors of two after d actual odd shortcuts."""
    t = 0
    while d:
        if x % 2:
            d -= 1
            x = 3*x+1
        x //= 2
        t += 1
    return x << t


def brute(n, d, k):
    y = image(n, d) << k
    return Fraction(min(preimages(y, d, (n << k)+1)), 1 << k)


class DyadicTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = list(rows(7))

    def test_empty_prefix(self):
        for x in range(1, 60):
            self.assertEqual(minimum(x, 0, self.data[0]), x)
        self.assertEqual(window(0, self.data[0], 1, 99), 50)

    def test_small_inverse(self):
        for d, row in enumerate(self.data[:5]):
            for x in range(1, 32):
                value = minimum(x, d, row)
                self.assertEqual(value, brute(x, d, 3*d))
                self.assertEqual(value, brute(x, d, 3*d+1))
                self.assertEqual(minimum(8*x, d, row), 8*value)
                self.assertEqual(image(value.numerator, d),
                                 image(x, d)*value.denominator)
                if d:
                    self.assertLessEqual(value, minimum(x, d-1, self.data[d-1]))

    def test_fractional(self):
        self.assertEqual(brute(25, 3, 0), 25)
        self.assertEqual(minimum(25, 3, self.data[3]), Fraction(49, 2))
        self.assertEqual(brute(25, 3, 1), Fraction(49, 2))
        self.assertEqual(image(49, 3), 2*image(25, 3))
        self.assertEqual(self.data[3][11].progression(3, 11), (49, 256))

    def test_after_visit(self):
        for x, d, t in [(1, 0, 0), (8, 0, 3), (3, 2, 5), (5, 1, 4), (7, 5, 11)]:
            value = Fraction(1 << t, 1 << (2*d))
            for i in range(8):
                actual = minimum(x, i, self.data[i])
                if i < d:
                    self.assertGreater(actual, value)
                else:
                    self.assertEqual(actual, value)

    def test_clocks(self):
        for d, row in enumerate(self.data[1:5], 1):
            for v, e in row.items():
                a, step = e.progression(d, v)
                self.assertTrue(0 < a < step and a % 2)
                z = v if v % 2 else v + 3**d
                self.assertEqual(image(a, d), z << e.time)
                self.assertEqual(image(a+step, d), (z+2*3**d) << e.time)
                # At a shortest path the additional bits must all be necessary.
                k = e.time-e.cost
                paths = list(preimages(z << e.cost, d, (z << e.cost)+1))
                self.assertTrue(paths)
                self.assertTrue(all(x % 2 for x in paths))
                self.assertEqual(brute(paths[0], d, k), Fraction(a, 1 << k))
                if k:
                    self.assertGreater(brute(paths[0], d, k-1), Fraction(a, 1 << k))

    def test_branching(self):
        for d, prev in enumerate(self.data[:-1]):
            row = self.data[d+1]
            sizes = widths(prev, row)
            self.assertEqual(sum(sizes.values()), len(row))
            self.assertEqual(len(row), 2*3**d)
            self.assertTrue(all(0 <= w <= 3*d+4 and w % 2 == 0
                                for w in sizes.values()))
            loss = sum(Fraction(1, 1 << (e.time+sizes[v])) for v, e in prev.items())
            self.assertEqual(density(prev)-density(row), loss)
            for w, e in row.items():
                self.assertEqual(((w << e.gap)-3*e.parent-1) % (3**(d+1)), 0)
        self.assertEqual(widths(self.data[3], self.data[4])[25], 0)
        self.assertEqual(Counter(widths(self.data[3], self.data[4]).values()),
                         {0: 1, 2: 8, 4: 8, 6: 1})

    def test_period(self):
        for d, row in enumerate(self.data[1:5], 1):
            t = max(e.time for e in row.values())
            size = 1 << (t+1)
            kept = [x % 2 == 1 and minimum(x, d, row) == x
                    for x in range(2*size)]
            self.assertEqual(kept[:size], kept[size:])
            self.assertNotEqual(kept[:size//2], kept[size//2:size])
            self.assertEqual(sum(kept[:size]), density(row)*(size//2))
            for a in (0, 1, 7, 23):
                for length in (0, 1, 37, 57):
                    if a+length <= len(kept):
                        self.assertEqual(window(d, row, a, length),
                                         sum(kept[a:a+length]))

    def test_table(self):
        answers = [(2, 2, 2, 0, 0, Fraction(3, 4)),
                   (6, 6, 6, 0, 0, Fraction(39, 64)),
                   (18, 9, 10, 1, 4, Fraction(507, 1024)),
                   (54, 11, 12, 1, 16, Fraction(213, 512)),
                   (162, 14, 16, 3, 52, Fraction(23457, 65536)),
                   (486, 16, 18, 4, 176, Fraction(81759, 262144)),
                   (1458, 18, 21, 4, 568, Fraction(575961, 2097152))]
        for row, answer in zip(self.data[1:], answers):
            self.assertEqual(stats(row), answer)
        self.assertEqual(table(4), advance(4, self.data[3]))

    def test_input(self):
        with self.assertRaises(ValueError):
            table(-1)
        with self.assertRaises(ValueError):
            minimum(0, 1, self.data[1])
        with self.assertRaises(ValueError):
            window(2, self.data[2], -1, 12)
        with self.assertRaises(ValueError):
            self.data[1][1].source(1, 5)


if __name__ == "__main__":
    unittest.main()

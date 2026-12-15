"""Independent integer checks for the bounded path and interval examples."""

from itertools import product
from unittest import TestCase

from verify_linear_route import Center, Region, band, center, missed, unrank


def trace(target, exponents):
    value = target
    for e in exponents:
        child, rem = divmod((value << e)-1, 3)
        if rem or child <= value or not 2 <= e <= 108:
            raise AssertionError("invalid inverse edge")
        value = child
    return value


def first_one(y, budget):
    for t in range(budget+1):
        if y == 1:
            return t
        y = y//2 if y % 2 == 0 else 3*y+1
    return budget+1


class TestLinearRoute(TestCase):
    def test_six(self):
        for z in (1, 2, 4, 5, 7, 8):
            for s in range(2, 103):
                legal = [e for e in range(s+1, s+7)
                         if not ((z << e)-1) % 3 and ((z << e)-1) % 9]
                self.assertEqual(len(legal), 2)

    def test_seed(self):
        for b in (1, 2):
            lo, hi, count = band(b, 2, 1)
            self.assertEqual(count, 1)
            for t in range(lo, hi+1):
                # Full unit coverage modulo 3**(b+2), independent of z.
                offsets = {(3+(1 << k)) % 3**(b+2)
                           for k in range(max(2, t-108), min(108, t-3)+1)}
                self.assertEqual(offsets, {i for i in range(3**(b+2)) if i % 3})

    def test_endpoints(self):
        for q, z, b in product(range(1, 9), (1, 2, 13), (1, 2)):
            lo, hi, count = band(b, 6, q)
            for r, t, rank in product(range(3**b), (lo, hi), (0, count-1)):
                y, word = unrank(z, b, r, 6, t, q, rank)
                self.assertEqual(len(word), 6)
                self.assertEqual(sum(word), t)
                self.assertEqual(y, trace(z, word))
                self.assertEqual(y % 3**b, r)

    def test_multiplicity(self):
        self.assertEqual(band(2, 5, 8), Region(208, 346, 4096))
        seen = set()
        for rank in range(4096):
            y, word = unrank(1, 2, 7, 5, 275, 8, rank)
            if rank == 2026:
                self.assertEqual(word, (34, 61, 40, 55, 85))
            self.assertEqual(y, trace(1, word))
            self.assertEqual(y % 9, 7)
            self.assertEqual((len(word), sum(word)), (5, 275))
            seen.add(y)
        self.assertEqual(len(seen), 4096)

    def test_centers(self):
        self.assertEqual(center(10**6, 1), Center(3, 37, 79, 1321429, 1342403))
        self.assertEqual(center(10**6, 7), Center(2, 24, 56, 1785446, 1785943))
        for z, k in product((1, 2, 5, 17, 10**12+1), range(25)):
            for x in (z << (5*k+3), (z << (5*k+8))-1):
                scale, d, t, lo, hi = center(x, z)
                self.assertEqual(k, scale)
                self.assertIn(d, (12*k, 12*k+1))
                self.assertGreaterEqual(t, 2*d)
                self.assertLessEqual(t+d, 37*k+11)
                self.assertLessEqual(4*3**d*x, 3*(z << t))
                self.assertLess(z << t, 2*3**d*x)
                self.assertTrue(x < lo and hi < 2*x)

    def test_missed(self):
        for budget, counts in [(0, [249]*4), (100, [17, 8, 12, 12]),
                               (140, [1, 0, 0, 1]), (150, [0]*4)]:
            visits = [first_one(y, budget) for y in range(2000)]
            for r in range(4):
                expected = [a for a in range(1001, 1997)
                            if a % 4 == r and min(visits[a:a+4]) > budget]
                self.assertEqual(len(expected), counts[r])
                self.assertEqual(missed(2, 1000, budget, r), expected)
        self.assertEqual(missed(2, 1000, 100, 0)[0], 1032)
        self.assertEqual(missed(0, 2, 6, 0), [3])
        self.assertEqual(missed(0, 2, 7, 0), [])

    def test_validation(self):
        for b, d, q in [(0, 2, 1), (3, 2, 1), (2, 1, 1), (2, 3, 0), (2, 3, 9)]:
            with self.assertRaises(ValueError):
                band(b, d, q)
        for z, r, t, i in [(3, 1, 275, 0), (1, 9, 275, 0), (1, 1, 207, 0),
                            (1, 1, 347, 0), (1, 1, 275, 4096), (1, 1, 275, -1)]:
            with self.assertRaises(ValueError):
                unrank(z, 2, r, 5, t, 8, i)
        for x, z in [(7, 1), (100, 3), (10, 0)]:
            with self.assertRaises(ValueError):
                center(x, z)
        for n, x, budget, r in [(2, 5, 9, 4), (0, 2, -1, 0)]:
            with self.assertRaises(ValueError):
                missed(n, x, budget, r)

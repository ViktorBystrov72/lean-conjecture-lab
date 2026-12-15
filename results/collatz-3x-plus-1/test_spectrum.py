"""Finite inverse trees, binary cuts, leading coefficients and delayed answers."""

from __future__ import annotations

from collections import Counter
import unittest

from verify_census import span
from verify_delay import Clock, Unresolved, clock
from verify_spectrum import budget, checked, compare, degree, pool, preimages, rows, top


def restored(x, d):
    """Take shortcuts until d odd inputs have been read."""
    t = 0
    while d:
        if x % 2:
            d -= 1
            x = 3*x+1
        x //= 2
        t += 1
    return x << t


class SpectrumTests(unittest.TestCase):
    def test_preimages(self):
        for d in range(6):
            counts = Counter(restored(x, d) for x in range(1, 101))
            for z in set(range(1, 101)) | set(counts):
                actual = sorted(preimages(z, d, 101))
                self.assertEqual(len(actual), counts[z])
                self.assertEqual(len(actual), len(set(actual)))
                self.assertTrue(all(0 < x < 101 and restored(x, d) == z for x in actual))

    def test_finite(self):
        for n in range(1, 16):
            for k in range(8):
                image = restored(n << k, k)
                for b in (0, n, n+1, 2*n):
                    direct = [x for x in range(1, b << k) if restored(x, k) == image]
                    self.assertEqual(checked(n, b, k), direct)

    def test_rows(self):
        for n in (1, 2, 3, 4, 5, 7, 8, 11):
            hit = clock(n, 20)
            self.assertIsInstance(hit, Clock)
            for b in (0, n, n+1):
                data = rows(hit, b)
                d = degree(hit, b)
                depth = budget(hit, b)
                self.assertLessEqual(depth, max(hit.d, 2*(d+1)))
                self.assertEqual(top(hit, b), data[-1])
                for j, row in enumerate(data):
                    expected = [w for w in range(1, b*3**j) if (not j or w % 3)
                                and restored(w, depth) == restored(n, j+depth)]
                    self.assertEqual(row, expected)
                for k in range(depth+3):
                    target = restored(n << k, depth)
                    full = sum(1 for _ in preimages(target, depth, b << k))
                    self.assertEqual(pool(data, k), full)
                    finite = len(checked(n, b, k))
                    self.assertLessEqual(finite, full)
                    if k >= depth:
                        self.assertEqual(finite, full)

    def test_leading(self):
        for n, b in ((8, 9), (2, 3), (3, 4), (11, 12), (7, 8)):
            hit = clock(n, 20)
            data = rows(hit, b)
            d = degree(hit, b)
            if not d:
                self.assertEqual(pool(data, 100), len(data[0]))
                continue
            h = span(0, d)
            for k in (0, 7, 31):
                delta = [pool(data, i+h)-pool(data, i) for i in range(k, k+d)]
                for _ in range(d-1):
                    delta = [y-x for x, y in zip(delta, delta[1:])]
                self.assertEqual(delta, [len(data[d])])

    def test_cutoffs(self):
        for n, t, a, inner, outer, last, depth in (
            (1, 0, 0, 0, 2, 1, 3), (2, 1, 0, 0, 1, 1, 2),
            (3, 5, 2, 1, 2, 1, 3), (5, 4, 1, 0, 1, 1, 2),
            (7, 11, 5, 4, 4, 2, 7), (8, 3, 0, 0, 0, 1, 0),
            (11, 10, 4, 3, 3, 2, 6), (27, 70, 41, 40, 40, 1, 63),
            (31, 67, 39, 38, 38, 1, 60), (993, 61, 32, 31, 31, 1, 49),
            (1455, 90, 50, 49, 49, 1, 77), (1456, 63, 33, 32, 32, 1, 51),
            (1723519, 349, 207, 206, 206, 1, 325),
        ):
            hit = clock(n, 300)
            self.assertEqual(hit, Clock(t, a))
            self.assertEqual((degree(hit, n), degree(hit, n+1)), (inner, outer))
            self.assertEqual((len(top(hit, n+1)), budget(hit, n+1)), (last, depth))
            if outer:
                self.assertLess(1 << (t+2*outer), 4**a*(n+1)*3**outer)
            self.assertLessEqual(4**a*(n+1)*3**(outer+1), 1 << (t+2*(outer+1)))

    def test_large_scale(self):
        data = rows(Clock(5, 2), 4)
        self.assertEqual(data, [[2, 3], [8, 10], [32]])
        self.assertEqual(pool(data, 10**12), 83333333334166666666668)

    def test_delay(self):
        self.assertEqual(compare(31, 32, 15), (0, 229, False))
        for h in range(2, 9):
            n = (1 << (h+1))*((2**(3*3**h)+1)//3**(h+1))-1
            self.assertEqual(clock(n, h+1), Clock(h+1+3*3**h, h+1))
            for k in range(h+1):
                left, total, _ = compare(n, n+1, k)
                self.assertEqual(left, 0)
                self.assertGreaterEqual(total, 1 << (k//6))

    def test_comparison_at_smaller_cutoffs(self):
        for n in (1, 3, 5, 11):
            for k in range(7):
                left = len(checked(n, n, k))
                for b in range(n+1):
                    self.assertEqual(compare(n, b, k), (left, len(checked(n, b, k)), True))

    def test_bounds(self):
        self.assertIsInstance(clock(27, 2), Unresolved)
        for call in (lambda: checked(0, 1, 2), lambda: checked(1, -1, 0),
                     lambda: checked(1, 2, -1), lambda: compare(5, -1, 1),
                     lambda: top(Clock(0, 0), -1), lambda: pool([], -1)):
            with self.assertRaises(ValueError):
                call()


if __name__ == "__main__":
    unittest.main()

"""Independent grid evaluation and small exact clocks."""

import cmath
from fractions import Fraction
from math import cos, pi, sin
import unittest

from verify_arc_clock import polynomial
from verify_arc_samples import allowance, cos_interval, evaluate, kernel, sample


def grid_sum(x, k, p, terms):
    # Direct complex samples, without using the closed formula for the mask.
    q = p << k
    size = q//8
    weights = {0: 1}
    for _ in range(2):
        for sign in (1, -1):
            w = {}
            for m, v in weights.items():
                for j in range(size):
                    r = m+sign*j
                    w[r] = w.get(r, 0)+v
            weights = w
    center = x << k
    out = 0j
    for j, w in weights.items():
        z = cmath.exp(2j*pi*j/q)
        f = sum(z**n/(1 << cost) for n, cost in terms)
        out += w*f/z**center
    return center*out/size**4


class SampleTests(unittest.TestCase):
    def test_square_roots(self):
        unit = 1 << 34
        for m in range(10):
            q = 1 << m
            for r in range(-q, q+1):
                l, h = cos_interval(r, q, unit)
                self.assertLessEqual(l, h)
                v = cos(2*pi*r/q)
                self.assertLessEqual(l/unit, v+1e-14)
                self.assertLessEqual(v, h/unit+1e-14)
                if q >= 8:
                    l, h = kernel(r, q, 32)
                    v = (sin(pi*r/8)/(q/8*sin(pi*r/q)))**4 if r % q else 1
                    self.assertTrue(0 <= l <= h <= 1 << 32)
                    self.assertLessEqual(l/(1 << 32), v+1e-11)
                    self.assertLessEqual(v, h/(1 << 32)+1e-11)
                    self.assertLessEqual(h-l, 2)

    def test_grid(self):
        terms = tuple(polynomial(10))
        for x, k, p in ((1, 1, 4), (2, 2, 4), (3, 3, 8), (5, 4, 16)):
            z = grid_sum(x, k, p, terms)
            s = evaluate(terms, x, k, p, 10, 57)
            self.assertLess(abs(z.imag), 1e-10)
            self.assertAlmostEqual(float(s.value[0]), z.real, places=9)
            self.assertAlmostEqual(float(s.value[1]), z.real, places=9)
            self.assertEqual(s.points, (p << k)//2-3)

    def test_times(self):
        for x, expected in ((1, 0), (2, 1), (3, 7), (5, 5), (12, 9), (27, None)):
            s = sample(x, 12, 2048, 25)
            d = 111 if x == 27 else expected
            v = Fraction(x, 1 << d)
            self.assertLessEqual(s.result.lower, v)
            self.assertLessEqual(v, s.result.upper)
            self.assertEqual(expected, s.result.time(x))
        for x in range(1, 38):
            y, d = x, 0
            while y != 1:
                y = 3*y+1 if y & 1 else y//2
                d += 1
            v = Fraction(x, 1 << d)
            for k, p, depth in ((0, 128, 1), (5, 128, 10), (18, 2048, 16)):
                s = sample(x, k, p, depth, bits=44)
                self.assertTrue(s.result.lower <= v <= s.result.upper)
                self.assertIn(s.result.time(x), (None, d))

    def test_bad_input(self):
        for x, k, p in ((0, 3, 8), (4, 2, 4), (1, -1, 8), (1, 0, 2), (2, 4, 6)):
            with self.assertRaises(ValueError):
                allowance(x, k, p)
        with self.assertRaises(ValueError):
            kernel(1, 3, 32)
        with self.assertRaises(ValueError):
            cos_interval(1, 7, 5)
        with self.assertRaises(ValueError):
            sample(1, 2, 4, 3, bits=0)


if __name__ == "__main__":
    unittest.main()

"""Independent checks of the inverse cut, its clock and the diagonal test."""

from fractions import Fraction
import unittest

from verify_dyadic import minimum, rows
from verify_increments import (avoids, barrier_check, budget_size, changes,
                               competitor, correction, first_drop, increment,
                               passes, passes_at, read, retained, window_check)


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

    def test_equal_corrections(self):
        for d, x in [(10, 14913), (11, 4971), (12, 1657)]:
            self.assertEqual(read(x, d), (22, 211))
            self.assertTrue(retained(x, d))
            self.assertEqual(3**d*x, 3**12*1657)
        for d in range(3, 9):
            for v in self.data[d]:
                zeroes = []
                for k in range(d-2, d+1):
                    row = self.data[k]
                    old = self.data[k-1]
                    z = v if v % 2 else v + 3**d
                    zeroes.append(increment(k, z, old, row) == 0)
                self.assertFalse(all(zeroes))
                if zeroes[-2:] == [True, True]:
                    self.assertEqual(self.data[d][v].source(d, z) % 16, 9)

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

    def test_portion(self):
        for d in range(1, 9):
            for z in range(1, 9):
                r = correction(d, z, self.data[d])/z if z % 3 else Fraction()
                self.assertTrue(passes_at(d, z, r.numerator, r.denominator))
                if r:
                    self.assertFalse(passes_at(d, z, r.numerator-1, r.denominator))
                self.assertEqual(passes_at(d, z, 1, 32), r <= Fraction(1, 32))

    def test_budget(self):
        for bound in [0, 1, 7, 15**20-1, 15**20]:
            self.assertEqual(budget_size(bound), bound)
        for r in (15, 16, 100, 10**15):
            self.assertEqual(budget_size(r**20), 15*r**19)
            for j in (-2, -1, 0, 1, 2):
                b = r**20+j
                d = budget_size(b)
                self.assertLessEqual(d, b)
                self.assertLess((d-1)**20, 15**20*b**19)
                self.assertTrue(d == b or d**20 >= 15**20*b**19)

    def test_returns(self):
        self.assertFalse(avoids(1, 2))
        self.assertTrue(avoids(2, 1))
        for z in range(1, 35):
            for d in range(20):
                self.assertEqual(avoids(z, d), all(forward(z, j)[0] != z
                                 for j in range(1, d+1)))

    def test_barrier(self):
        self.assertTrue(barrier_check(2, 2))
        self.assertFalse(barrier_check(3, 3))
        self.assertFalse(barrier_check(1, 8, 7))
        for b in range(8):
            for d in range(8):
                for m in range(b+2):
                    expected = m <= b <= d
                    for z in range(b+1, (3*b+1)//2+1):
                        if z % 3 == 2:
                            v = correction(d+1, z, self.data[d+1])
                            expected &= v*(32*m+1) <= z
                    self.assertEqual(barrier_check(m, b, d), expected)
                    if b == d:
                        self.assertEqual(barrier_check(m, b), expected)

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
                        (passes_at, (0, 1, 0, 1)), (budget_size, (-1,)),
                        (avoids, (0, 1)), (avoids, (1, -1)),
                        (barrier_check, (-1, 2)), (barrier_check, (1, 2, -1)),
                        (increment, (1, 2, {}, {})), (first_drop, (0, 5))]:
            with self.assertRaises(ValueError):
                f(*args)


if __name__ == "__main__":
    unittest.main()

"""Independent tests of the candidate count, binary lifts and auxiliary path."""

from __future__ import annotations

from fractions import Fraction
import unittest

from verify_delay import Clock
from verify_residue import (
    Pending, Query, from_later_visit, last_shadow, prefix, queries, slot, solve, upper_sum,
)


def first(x: int) -> Clock:
    steps, odd = 0, 0
    while x != 1:
        if steps == 10000:
            raise AssertionError("ordinary reference exceeded the test budget")
        if x % 2:
            x = 3 * x + 1
            odd += 1
        else:
            x //= 2
        steps += 1
    return Clock(steps - odd, odd)


def literal(x: int, t: int) -> tuple[int, int]:
    odd = 0
    for _ in range(t):
        if x % 2:
            odd += 1
            x = 3 * x + 1
        x //= 2
    return x, odd


def shadow(x: int) -> int:
    r = Fraction(2)
    for k in range(1, 257):
        if x % 2:
            x, r = 3 * x + 1, 3 * r + 1
        x, r = x // 2, r / 2
        if r <= 2:
            return k
    raise AssertionError("auxiliary value stayed high")


class ResidueTests(unittest.TestCase):
    def test_small_bound(self):
        maximum = Fraction()
        for x in range(1, 16384):
            c = first(x)
            self.assertEqual(solve(x, 174), c)
            self.assertEqual(slot(x, c.d), c.t)
            self.assertEqual((x * 6**c.d - 1).bit_length(), c.time)
            maximum = max(maximum, c.residue(x))
        self.assertEqual(maximum, Fraction(1 << 61, 993 * 3**32))
        self.assertLess(maximum, Fraction(251, 200))

    def test_lift(self):
        for x in (1, 3, 5, 27, 1394431, 1723519, 2**93 - 5, 2**400 + 2571):
            for t in (0, 1, 2, 9, 10, 11, 31, 100, 174, 300, 1400):
                self.assertEqual(prefix(x, t), literal(x, t))

    def test_cut(self):
        for x in (1, 2, 3, 7, 27, 993, 6171, 16383, 1723519, 2**72 - 1):
            c = first(x)
            history = list(queries(x, c.t))
            self.assertEqual(history[-1], Query(c.d, c.t, c.d, 1))
            self.assertLessEqual(len(history), c.d + 1)
            for q in history[:-1]:
                self.assertLess(q.guess, q.odd)
                self.assertLessEqual(q.odd, c.d)
                self.assertTrue(1 << q.shortcuts < x * 3**q.odd)
            for d in range(c.d + 20):
                k = slot(x, d)
                self.assertLessEqual(x * 3**d, 1 << k)
                self.assertLess(1 << k, 2 * x * 3**d)
                self.assertEqual(literal(x, k)[1] <= d, c.d <= d)

    def test_later_visit(self):
        for x in (1, 2, 5, 27, 993, 6171, 1723519, 2**100 - 1):
            c = first(x)
            for pairs in (0, 1, 2, 15, 100, 3000):
                self.assertEqual(from_later_visit(x, c.t + 2 * pairs), c)
            with self.assertRaises(ValueError):
                from_later_visit(x, c.t + 1)

    def test_budget(self):
        self.assertEqual(solve(1, 0), Clock(0, 0))
        self.assertEqual(slot(1, 3), 5)
        self.assertEqual(prefix(1, slot(1, 3)), (2, 3))
        self.assertEqual(list(queries(1, 5)), [Query(0, 0, 0, 1)])
        self.assertEqual(solve(2**200, 199), Pending(0, 200))
        self.assertEqual(solve(2**200, 200), Clock(200, 0))
        self.assertEqual(solve(27, 69), Pending(41, 70))
        self.assertEqual(solve(27, 70), Clock(70, 41))
        self.assertEqual(solve(1723519, 348), Pending(207, 349))
        self.assertEqual(solve(1723519, 349), Clock(349, 207))
        for x, k in ((0, 13), (-1, 0), (1, -1)):
            for fn in (solve, prefix, slot):
                with self.assertRaises(ValueError):
                    fn(x, k)

    def test_shadow(self):
        for bits in range(1, 11):
            k, arg = max((shadow(x), -x) for x in range(1, 1 << bits, 2))
            self.assertEqual(last_shadow(bits, 256), (k, -arg))
        self.assertEqual(shadow(1394431), 256)
        with self.assertRaises(ValueError):
            last_shadow(1, 1)
        with self.assertRaises(ValueError):
            last_shadow(1, 0)

    def test_potential(self):
        for k in range(10):
            total = 0
            for r in range(1 << k):
                x, word = r, []
                for _ in range(k):
                    word.append(x % 2)
                    x = (3 * x + 1) // 2 if x % 2 else x // 2
                u = Fraction(2)
                for odd in reversed(word):
                    u = max(Fraction(2), (2 * u - 1) / 3) if odd else 2 * u
                total += Fraction(1350000, u + 2) // 1 + 1
            self.assertEqual(total, upper_sum(k))
        self.assertEqual(upper_sum(17), 11179331229)


if __name__ == "__main__":
    unittest.main()

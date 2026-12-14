import unittest
from fractions import Fraction

from verify_delay import Clock
from verify_joint import Reading, clocks, constants, fee, passes, reading, row, ternary
from verify_residue import prefix, solve


def band(q, k, fn):
    p = 2**(k + 1)
    return sum(fn(x) / (x - 2) for x in range(3 * q * p, 6 * q * p) if x % 3)


class JointTests(unittest.TestCase):
    def test_ternary(self):
        for i in (0, 1, 7, 34, 150, 2000):
            x = 3**i
            self.assertEqual(ternary(x), i)
            self.assertEqual(ternary(x * 3 - 1), i)
        with self.assertRaises(ValueError):
            ternary(0)

    def test_endpoint(self):
        self.assertEqual(reading(1723519, 162), Reading(162, 278, 13736, 171, 171, True))
        self.assertFalse(reading(1723519, 163).high_simple)
        self.assertEqual(reading(1, 3), Reading(3, 5, 2, 3, 4, False))
        for x, last in ((1394431, 151), (1723519, 162), (2**71 - 1, 283)):
            for j in range(last + 1):
                r = reading(x, j)
                self.assertTrue(r.high_simple)
                self.assertEqual((r.endpoint, r.odd), prefix(x, r.shortcuts))
                self.assertEqual(r.odd, r.prediction)
                self.assertTrue(3**r.odd < 3**j * 2 * r.endpoint < 3**(r.odd + 1))

    def test_binary_clocks(self):
        for x in (1, 2, 3, 27, 993, 6171, 1394431, 1723519, 2**71 - 1):
            c = solve(x, 1000)
            self.assertIsInstance(c, Clock)
            self.assertEqual(clocks(x, 1, c.d), c)
            for t in range(c.t + 1):
                y, u = prefix(x, t)
                self.assertEqual(clocks(x, y, u), Clock(t, u))
        self.assertEqual(clocks(2, 3, 0), Clock(0, 0))
        for a, b, d in ((0, 1, 0), (1, 0, 1), (1, 1, -1), (1, 6, 1), (1, 2, 0)):
            with self.assertRaises(ValueError):
                clocks(a, b, d)

    def test_aggregate(self):
        self.assertTrue(passes([], without_one=True))
        self.assertTrue(passes([Clock(2, 1)], without_one=False))
        self.assertFalse(passes([Clock(1, 1)], without_one=False))
        self.assertFalse(passes([Clock(3, 1)], without_one=False))
        # These are arithmetic pairs, with no assertion of actual cycles.
        a, b = Clock(10, 6), Clock(13, 8)
        for pair in ([a], [b]):
            self.assertTrue(passes(pair, without_one=True))
        self.assertFalse(passes([a, b], without_one=True))
        self.assertTrue(passes([a, b], without_one=False))

    def test_difference(self):
        for k in range(6):
            p = 2**(k + 2)
            loss = [fee(a, k) - fee(a, k + 1) for a in range(p)]
            self.assertGreaterEqual(min(loss), 0)
            half = sum(fee(x, k) for x in range(p // 2))
            self.assertEqual(sum(loss), 2 * half - sum(fee(x, k + 1) for x in range(p)))
            for q in (1, 2, 4):
                direct = band(2 * q, k, lambda x: fee(x, k))
                refined = band(q, k + 1, lambda x: fee(x, k + 1))
                self.assertEqual(direct - refined,
                                 sum(row(q, p, a) * loss[a] / p for a in range(p)))

    def test_certificate(self):
        cap, high = constants()
        self.assertEqual(cap, Fraction(38852326, 100000000))
        self.assertLess(high, Fraction(405, 1000))


if __name__ == "__main__":
    unittest.main()

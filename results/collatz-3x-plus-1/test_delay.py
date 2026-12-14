"""Check the restored clock against the ordinary map and the crossing literally."""

from __future__ import annotations

from fractions import Fraction
from math import log
from itertools import combinations
import unittest

from verify_delay import Alarm, Clock, Unresolved, alarm, chain, clock, forecast, from_positions


def ordinary(x: int) -> tuple[int, int]:
    steps = odd = 0
    while x != 1:
        if steps >= 10000:
            raise AssertionError("ordinary reference exceeded the test budget")
        if x % 2:
            odd += 1
            x = 3 * x + 1
        else:
            x //= 2
        steps += 1
    return steps, odd


def literal_alarm(x: int, limit: int) -> Alarm | None:
    y = x
    lhs, rhs = x**147, 2**1911
    odd = 0
    for s in range(limit + 1):
        if lhs < rhs:
            return Alarm(s, odd)
        if y % 2:
            lhs *= 2**233
            odd += 1
            y = (3 * y + 1) // 2
        else:
            y //= 2
        rhs *= 2**147
    return None


class FirstVisitTests(unittest.TestCase):
    def test_clocks(self):
        for x, t, d in [(1, 0, 0), (2**99, 99, 0), (5, 4, 1), (27, 70, 41),
                        (6171, 165, 96), (1723519, 349, 207)]:
            c = clock(x, d)
            self.assertIsInstance(c, Clock)
            self.assertEqual(c, Clock(t, d))
            self.assertEqual(ordinary(x), (c.time, c.d))
            self.assertGreaterEqual(c.residue(x), 1)
            self.assertEqual(forecast(x, t), c.time)
            self.assertEqual(forecast(x, t + 10), c.time)
        self.assertEqual(clock(27, 40), Unresolved(5, 106))
        self.assertIsInstance(clock(27, 40), Unresolved)
        self.assertEqual(clock(2**7 * 5, 0), Unresolved(5, 7))
        self.assertIsNone(alarm(8192, 0))
        self.assertEqual(alarm(8192, 1), Alarm(1, 0))

    def test_cutoff(self):
        maximum = 0
        for x in range(1, 8192):
            elapsed, odd = ordinary(x)
            c = clock(x, 261)
            self.assertIsInstance(c, Clock)
            self.assertEqual(c, Clock(elapsed - odd, odd))
            maximum = max(maximum, elapsed)
        self.assertEqual(maximum, 261)

    def test_barrier(self):
        for x in [1, 8191, 8192, 8193, 2**35, 1723519, 2**42 - 1, 2**71 + 17]:
            c = clock(x, 10000)
            self.assertIsInstance(c, Clock)
            a = alarm(x, c.t)
            self.assertIsNotNone(a)
            self.assertEqual(a, literal_alarm(x, c.t))
            if a.s:
                self.assertIsNone(alarm(x, a.s - 1))
            self.assertLessEqual(a.interval[0], c.time)
            self.assertLessEqual(c.time, a.interval[1])
        self.assertEqual(alarm(1723519, 279), Alarm(279, 171))

    def test_forecast(self):
        self.assertAlmostEqual(forecast(1723519, 40), 249.39957837152443)
        self.assertEqual(Clock(61, 32).residue(993), Fraction(2**61, 993 * 3**32))
        for x in (3, 27, 993, 10087, 1723519):
            c = clock(x, 1000)
            self.assertIsInstance(c, Clock)
            y, skew = x, 0
            for s in range(c.t):
                err = (c.time - forecast(x, s)) * log(4 / 3)
                expected = (c.skew - skew) * log(6) + 3 * log(c.residue(x))
                self.assertAlmostEqual(err, expected, places=10)
                skew += 1 if y % 2 else -1
                y = (3 * y + 1) // 2 if y % 2 else y // 2

    def test_chain(self):
        for k, s, m in [(5, 1, 0), (24, 8, 4), (72, 8, 20), (1024, 504, 172)]:
            rows = list(chain(k, s, m))
            self.assertEqual(len(rows), m + 1)
            self.assertEqual(len({x for x, _ in rows}), m + 1)
            self.assertEqual(len({x % (1 << s) for x, _ in rows}), 1)
            previous = None
            for i, (x, c) in enumerate(rows):
                self.assertEqual(x.bit_length(), k + 1)
                self.assertEqual((3 * x + 1) % 2**s, 0)
                self.assertEqual(c.d, i + 2)
                self.assertEqual(ordinary(x), (c.time, c.d))
                self.assertEqual(c, clock(x, c.d))
                if previous is None:
                    self.assertEqual(c.time, k + 6)
                else:
                    self.assertIn(c.time - previous, (2, 3))
                previous = c.time

    def test_position_equation(self):
        for n in [*range(1, 1024), 1723519]:
            t, y, positions = 0, n, []
            while y != 1 and t < 1024:
                if y % 2:
                    positions.append(t)
                    y = 3 * y + 1
                y //= 2
                t += 1
            self.assertEqual(y, 1)
            self.assertEqual(from_positions(t, positions), n)
            self.assertIsNone(from_positions(t + 2, positions + [t]))
        self.assertIsNone(from_positions(9, [1, 1]))
        self.assertIsNone(from_positions(9, [4, 2]))
        self.assertIsNone(from_positions(9, [-1]))
        for t in range(12):
            for d in range(t + 1):
                for positions in combinations(range(t), d):
                    n = from_positions(t, positions)
                    if n is not None:
                        self.assertEqual(ordinary(n), (t + d, d))
                    self.assertIsNone(from_positions(t, positions, cycle=True))

    def test_invalid(self):
        for fn in (clock, forecast, alarm):
            with self.assertRaises(ValueError):
                fn(0, 1)
            with self.assertRaises(ValueError):
                fn(1, -1)
        for args in [(8, 0, 1), (10, 1, -1), (7, 1, 1)]:
            with self.assertRaises(ValueError):
                list(chain(*args))


if __name__ == "__main__":
    unittest.main()

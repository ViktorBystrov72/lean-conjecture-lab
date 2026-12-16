"""Independent checks of the clock tests and their refusal cases."""

from __future__ import annotations

import unittest

from verify_clock_formula import (
    certificate, fixed, forecast, graph, level, lift, read, short_cuts, six,
)
from verify_delay import Clock


def ordinary(x: int, limit: int = 10_000) -> Clock:
    """Count the two kinds of ordinary input up to the first 1."""
    t = d = 0
    while x != 1 and t + d < limit:
        if x & 1:
            x = 3*x + 1
            d += 1
        else:
            x //= 2
            t += 1
    if x != 1:
        raise AssertionError("the reference budget was exhausted")
    return Clock(t, d)


def parents(y: int) -> list[int]:
    return [(64*y - 2**i)//3 for i in range(6) if (64*y - 2**i) % 3 == 0]


class ClockFormulaTests(unittest.TestCase):
    def test_integer_levels(self):
        for a, b, root in [(1, 2, 1), (1, 6, 4), (5, 20, 4), (0, 3, 4)]:
            for d in (0, 1, 2, 3, 17, 100, 401):
                cutoff = (root << (b*d)) // 3**(a*d)
                for x in range(max(1, cutoff-1), cutoff+3):
                    n = level(x, a, b, root)
                    self.assertEqual(n <= d, x <= cutoff)
                    self.assertLessEqual(3**(a*n)*x, root << (b*n))
                    if n:
                        self.assertGreater(3**(a*(n-1))*x, root << (b*(n-1)))

    def test_affine_composition(self):
        for x in [*range(101), 2**100+3, 3**91, 2**151-1]:
            y, d = x, 0
            for i in range(32):
                self.assertEqual(lift(x, i), (y, d))
                if y % 2:
                    y = 3*y+1
                    d += 1
                y //= 2

    def test_cut_endpoints(self):
        self.assertEqual(short_cuts(1, 1), [0])
        self.assertEqual(certificate(1, [0]), Clock(0, 0))
        self.assertEqual(forecast(2), 3)
        self.assertIsNone(short_cuts(2, 32))
        self.assertIsNone(short_cuts(159, 17))
        self.assertEqual(short_cuts(159, 18), [0, 18])
        self.assertEqual(read(377, 1), 283)
        self.assertEqual(certificate(377, [0, 1, 21]), Clock(42, 21))
        self.assertIsNotNone(short_cuts(377, 20))
        for invalid in ([], [0], [1, 21], [0, 1, 20], [0, 1, 1, 21],
                        [0, 2, 1, 21], [0, 20, 21], [0, -1, 21]):
            self.assertIsNone(certificate(377, invalid))
        self.assertEqual(certificate(1588702, [0, 50]), Clock(100, 50))

    def test_full_cut_equivalence(self):
        for x in range(1, 1025):
            c = ordinary(x)
            d = forecast(x)
            want = c if c.time == 3*d else None
            cuts = [0, d] if d else [0]
            self.assertEqual(certificate(x, cuts), want)
            found = short_cuts(x, 32)
            self.assertEqual(found is not None, want is not None)
            if found is not None:
                self.assertEqual(certificate(x, found), c)

    def test_finest_cuts(self):
        # Compute all admissible prefixes directly from the two clocks.
        for x in [1, 159, 283, 377, 502, 503, 1588702, 2709669285151,
                  8239928228017001346425403]:
            d = forecast(x)
            y, count = x, 0
            actual = [0]
            for i in range(1, d + 1):
                for _ in range(2):
                    if y & 1:
                        count += 1
                        y = 3*y + 1
                    y //= 2
                if count == i and y == read(x, i):
                    actual.append(i)
            self.assertEqual(actual[-1], d)
            widest = max((j-i for i, j in zip(actual, actual[1:])), default=1)
            self.assertEqual(short_cuts(x, widest), actual)
            self.assertEqual(short_cuts(x, d + 1), actual)
            if widest > 1:
                self.assertIsNone(short_cuts(x, widest - 1))
        self.assertEqual(actual, [0, 4, 5, 49, 50, 132, 133, 138, 200])

    def test_exact_six_bit_mask(self):
        self.assertEqual(six(4), Clock(2, 0))
        for x in (80, 84, 85):
            self.assertEqual(six(x), Clock(8, 1))
        for x in range(1, 4097):
            got = six(x)
            self.assertEqual(fixed(x, 1, 6), got)
            if got is not None:
                self.assertEqual(got, ordinary(x))
            for a, b in [(0, 1), (1, 3), (2, 5), (3, 7)]:
                other = fixed(x, a, b)
                if other is not None:
                    self.assertEqual(other, ordinary(x))

    def test_six_bit_cardinality(self):
        roots = {4}
        for n in range(1, 10):
            roots = {x for y in roots for x in parents(y)}
            self.assertEqual(len(roots), 3 * 2**(n-1))
            self.assertEqual(sum(x % 3 != 0 for x in roots), 2**n)
            for x in roots:
                self.assertEqual(six(x), Clock(6*n+2, n))
                self.assertEqual(six(x), ordinary(x))

    def test_long_mask_without_iterating_forward(self):
        x = 4
        for _ in range(1000):
            x = next(y for y in parents(x) if y % 3)
        self.assertGreater(x.bit_length(), 4000)
        self.assertEqual(six(x), Clock(6002, 1000))
        self.assertEqual(fixed(x, 1, 6), six(x))

    def test_graph_horizon_and_band(self):
        self.assertEqual(graph(1, 0, 1), Clock(0, 0))
        self.assertIsNone(graph(2, 0, 1))
        self.assertEqual(graph(2, 1, 1), Clock(1, 0))
        self.assertIsNone(graph(4, 2, 1, 0))
        self.assertEqual(graph(4, 2, 2, 0), Clock(2, 0))
        self.assertIsNone(graph(27, 69, 8))
        self.assertEqual(graph(27, 70, 70), Clock(70, 41))
        for x in range(1, 41):
            c = ordinary(x)
            for jump, band in [(1, None), (4, 3), (8, 0)]:
                result = graph(x, min(40, c.t + 3), jump, band)
                if result is not None:
                    self.assertEqual(result, c)
            if c.t < 32:
                self.assertEqual(graph(x, c.t, max(1, c.t)), c)

    def test_reject_invalid_inputs(self):
        for function, args in (
            (forecast, (0,)), (fixed, (1, 2, 3)), (fixed, (1, 3, 5)),
            (level, (2, -1, 2, 1)), (level, (2, 0, 0, 1)), (level, (2, 1, 2, 0)),
            (six, (-1,)), (lift, (-1, 1)), (lift, (1, -1)),
            (graph, (2, 5, 0)), (graph, (2, -1, 1)), (graph, (2, 2, 1, -1)),
            (short_cuts, (159, 0)),
        ):
            with self.assertRaises(ValueError):
                function(*args)


if __name__ == "__main__":
    unittest.main()

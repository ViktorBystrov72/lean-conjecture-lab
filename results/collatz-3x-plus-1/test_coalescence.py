"""Independent checks of prefix tests, ordinary clocks and exact extrapolation."""

from __future__ import annotations

from itertools import product
from math import comb
import unittest

from test_census import inverse
from test_residue import first, literal
from verify_census import cell, size, span
from verify_coalescence import Prefix, count, first_mergers, horizon, minimum, schedule


def brute(width, k, d, y):
    sources = inverse(k, d, y)
    return {x for x in sources if all(x+i in sources for i in range(1, width))}


def split_count(width, k, d, y):
    """Use a fixed cut at h and the forward cell recurrence."""
    h = min(k, horizon(d))
    total = 0
    for x in range(1 << h):
        z, p = literal(x, h)
        if p <= d and all(literal(x+i, h) == (z, p) for i in range(1, width)):
            total += cell(k-h, d-p, y, p, z)
    return total


class CoalescenceTests(unittest.TestCase):
    def test_horizon(self):
        self.assertEqual([horizon(i) for i in range(8)], [1, 4, 8, 13, 20, 28, 38, 49])
        for d in range(4):
            h = horizon(d)
            for x in range(1 << h):
                a, b = literal(x, h), literal(x+1, h)
                if max(a[1], b[1]) <= d:
                    self.assertEqual(a, b)

    def test_first_mergers(self):
        self.assertEqual(sorted(first_mergers(5, 4)), [
            Prefix(8, 98, 3, 11), Prefix(9, 290, 4, 47), Prefix(10, 130, 4, 11),
            Prefix(11, 944, 4, 38), Prefix(11, 945, 4, 38), Prefix(11, 1172, 4, 47)])
        for width, d in ((2, 6), (3, 5), (5, 5)):
            leaves = list(first_mergers(width, d))
            for t, a, p, z in leaves:
                self.assertLess(a, 1 << t)
                self.assertLess(z, 3**p)
                self.assertEqual({literal(a+i, t) for i in range(width)}, {(z, p)})
                self.assertGreater(len({literal(a+i, t-1) for i in range(width)}), 1)
            self.assertEqual(list(first_mergers(width, d, 7)), [s for s in leaves if s.t <= 7])

    def test_schedules(self):
        expected = [(1, 1, {7}), (2, 1, {14}), (3, 2, {24}), (3, 1, {24}),
                    (4, 1, {64}), (5, 1, {121}), (6, 9, {190, 286, 340, 449}),
                    (6, 5, {190, 340, 449}), (6, 2, {449}), (6, 1, {449}),
                    (7, 2, {451, 884})]
        for width, (p, m, times) in enumerate(expected, 2):
            weight, leaves = minimum(width)
            self.assertEqual((weight, len(leaves)), (p, m))
            self.assertEqual({schedule(s).time for s in leaves}, times)
            for prefix in leaves:
                time, period, offset = schedule(prefix)
                for j in range(2):
                    t = time + period*j - p
                    x, rem = divmod((1 << t) - offset, 3**p)
                    self.assertEqual(rem, 0)
                    self.assertEqual(x % (1 << prefix.t), prefix.a)
                    self.assertEqual({first(x+i) for i in range(width)}, {(t, p)})
        self.assertEqual(brute(5, 19, 3, 4), {77666})

    def test_inverse(self):
        for width, k, y in product((1, 2, 3, 5), range(14), (0, 1, 2, 3, 4, 19)):
            for d in range(min(k+1, 5) + 1):
                self.assertEqual(count(width, k, d, y), len(brute(width, k, d, y)),
                                 (width, k, d, y))

    def test_large_times(self):
        for k in (27, 90, 10**30):
            for d in range(4):
                self.assertEqual(count(1, k, d), size(k, d))
                for width in (2, 3, 5):
                    self.assertEqual(count(width, k, d), split_count(width, k, d, 4))
        for width, k, d, y in ((2, 101, 4, 17), (3, 237, 5, 2000),
                               (5, 10**30, 5, 4), (5, 10**30, 6, 4)):
            reference = sum(cell(k-s.t, d-s.p, y, s.p, s.z)
                            for s in first_mergers(width, d))
            self.assertEqual(count(width, k, d, y), reference)

    def test_differences(self):
        for width, d in ((2, 1), (2, 4), (3, 4), (4, 5), (5, 6)):
            p, leaves = minimum(width)
            h, turn = horizon(d), span(0, d)
            values = [count(width, h + i*turn, d) for i in range(d-p+3)]
            for _ in range(d-p):
                values = [b-a for a, b in zip(values, values[1:])]
            if d > p:
                self.assertEqual(values[0], len(leaves)*turn**(d-p-1))
            self.assertEqual(len(set(values)), 1)

    def test_sparse_error(self):
        for width, h, p, m in ((2, 3, 1, 1), (3, 6, 2, 1), (4, 9, 3, 2), (5, 9, 3, 1)):
            loss = m*(3**p + h) + 3**p*width*comb(h, p+1)
            for k in (h, h+1, 200, 10**10):
                for d in (1, 2):
                    err = abs(3**p*count(width, k, p+d) - m*size(k, d))
                    self.assertLessEqual(err, loss*size(k, d-1))

    def test_invalid(self):
        for args in [(0, 0, 0), (2, -1, 0), (2, 0, -1), (1, 2, 1, -3)]:
            with self.assertRaises(ValueError):
                count(*args)
        with self.assertRaises(ValueError):
            schedule(Prefix(0, 0, 0, 0))


if __name__ == "__main__":
    unittest.main()

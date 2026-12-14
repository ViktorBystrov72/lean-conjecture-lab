"""Exact comparisons with trajectories, inverse paths and finite differences."""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
from math import comb
import unittest

from test_residue import first, literal
from verify_census import cell, size, snapshots, span


def inverse(k, d, y):
    if k < d:
        return set()
    if d == 0:
        return {y << k}
    result = inverse(k - 1, d, 2 * y)
    if y % 3 == 2:
        result.update(inverse(k - 1, d - 1, (2 * y - 1) // 3))
    return result


class CensusTests(unittest.TestCase):
    def test_short_sources(self):
        for k in range(11):
            counts = Counter(literal(x, k) for x in range(1 << k))
            for d in range(min(k, 4) + 1):
                self.assertEqual(sum(c for (_, j), c in counts.items() if j == d), comb(k, d))
                for y in range(3**d):
                    total = size(k, d, y)
                    self.assertEqual(total, counts[y, d])
                    if y % 3 and d:
                        normalized = span(0, d) * total
                        self.assertLessEqual(comb(max(0, k - (3*d - 2)), d), normalized)
                        self.assertLessEqual(normalized, comb(k + 3*d - 2, d))

    def test_first_visits(self):
        for k in range(14):
            for d in range(k + 1):
                sources = inverse(k, d, 4)
                self.assertEqual(len(sources), size(k, d))
                for x in sources:
                    self.assertEqual(first(x), (k + 2, d))
        self.assertEqual(inverse(2, 1, 4), {5})

    def test_cells(self):
        for k in (0, 1, 2, 5, 10, 14, 21):
            for d in range(4):
                for y in (1, 2, 3, 4, 25):
                    counts = Counter(x % 3 for x in inverse(k, d, y))
                    for a in range(3):
                        self.assertEqual(cell(k, d, y, 1, a + 6), counts[a])
        self.assertEqual(size(162, 3), 38268)
        self.assertEqual([cell(162, 3, 4, 2, a) for a in range(9)], [4252] * 9)
        for k in (162, 163, 164):
            self.assertEqual(9 * cell(k, 3, 4, 2, 7), size(k, 3))
        for k in (0, 1, 5, 17, 26, 123):
            h = span(1, 2)
            tab = snapshots({k, k+h}, 2, 4, 1, 2)
            self.assertEqual(3 * (tab[k+h][2] - tab[k][2]), size(k+h, 2) - size(k, 2))

    def test_newton(self):
        # Independent interpolation on one progression from d + 1 direct counts.
        k = 10**30
        for d in range(1, 6):
            h = span(0, d)
            q, r = divmod(k, h)
            rows = snapshots({r + i*h for i in range(d + 2)}, d, 4)
            values = [rows[j][d] for j in sorted(rows)]
            expected = 0
            for i in range(d + 1):
                expected += comb(q, i) * values[0]
                values = [b - a for a, b in zip(values, values[1:])]
            self.assertEqual(values, [0])
            self.assertEqual(size(k, d), expected)
        self.assertEqual(size(k, 3), int(
            "9259259259259259259259259259217592592592592592592592592592564814814814814814814814814816"
        ))
        self.assertEqual(sum(cell(k, 3, 4, 2, a) for a in range(9)), size(k, 3))

    def test_mean_is_not_a_pointwise_upper_bound(self):
        self.assertEqual(Fraction(span(0, 5) * size(10, 5), comb(10, 5)), Fraction(9, 7))
        self.assertLess(span(0, 5) * size(15, 5), comb(15, 5))

    def test_invalid(self):
        self.assertEqual(size(0, 0, 0), 1)
        self.assertEqual(size(10**30, 0, 4), 1)
        self.assertEqual(size(0, 1, 4), 0)
        self.assertEqual(size(100, 2, 3), 0)
        self.assertEqual(snapshots(set(), 0, 0), {})
        with self.assertRaises(ValueError):
            size(-1, 0)
        with self.assertRaises(ValueError):
            cell(2, 1, 4, -1, 0)


if __name__ == "__main__":
    unittest.main()

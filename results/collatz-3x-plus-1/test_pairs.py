"""Check clock translations against ordinary trajectories and the inverse tree."""

from __future__ import annotations

import unittest

from test_census import inverse
from test_residue import first, literal
from verify_census import cell
from verify_linear_scan import grow
from verify_pairs import interval, layer, marked_counts, pair


class PairTests(unittest.TestCase):
    def test_pair(self):
        occupied = set()
        for x in list(range(1, 4097)) + [1723519, 2**80, 3 * 2**120, 2**100 - 1]:
            t, d = first(x)
            z = pair(x)
            self.assertEqual(z % 8, 4)
            self.assertLessEqual(96*x, z)
            self.assertLessEqual(z+1, 304*x)
            for w in (z, z+1):
                self.assertNotIn(w, occupied)
                occupied.add(w)
                self.assertEqual(grow(grow(grow(w))), grow(x) << 11)
                self.assertEqual(first(w), (t+11, d+2))
            self.assertEqual(literal(z, 3), literal(z+1, 3))
        self.assertEqual([pair(x) for x in (1, 2, 3, 12, 13, 27, 1723519)],
                         [212, 452, 724, 3012, 2956, 6212, 392196396])

    def test_capacity(self):
        for i in range(9):
            k = 2*i + 9
            for y in range(1, 27):
                if y % 3:
                    sources = {x for x in inverse(k, 2, y) if x % 3 == 2}
                    self.assertEqual(len(sources), cell(k, 2, y, 1, 2))
                    self.assertGreaterEqual(len(sources), i+1)
        for k in range(1, 56):
            for y in range(1, 27):
                if y % 3:
                    self.assertLessEqual(len(inverse(k, 1, y)), cell(k+8, 2, y, 1, 2))

    def test_layers(self):
        row = layer(12)
        self.assertEqual(sorted(row), [17, 96, 104, 106, 113, 640, 672, 680, 682, 4096])
        self.assertTrue(all(x+1 not in row for x in row))
        for d in range(18):
            before, after = layer(d), layer(d+13)
            transformed = {pair(x)+i for x in before for i in range(2)}
            self.assertEqual(len(transformed), 2*len(before))
            self.assertLessEqual(transformed, after)
            self.assertTrue(all(first(x).time == d for x in before))
            units = lambda k: sum(x % 3 != 0 for x in layer(k))
            self.assertLessEqual(3 * units(d+2), units(d+9))
            self.assertLessEqual(len(before), units(d+9))

    def test_intervals(self):
        for s, a, length, modulus in ((3, 4, 2, 1), (5, 4, 3, 1), (5, 4, 2, 2), (8, 98, 3, 3)):
            _, p = literal(a, s)
            k = 6 * 3**p
            for r in (0, 1, 29):
                occupied = set()
                for x in list(range(1, 129)) + [993, 1723519, 3 * 2**100]:
                    t, d = first(x)
                    z, count, shift = interval(x, s, a, length, modulus, r)
                    self.assertEqual(shift, (s+k+2, p+1))
                    self.assertEqual(z % modulus, r % modulus)
                    self.assertEqual(count, length)
                    self.assertLessEqual(x, z)
                    self.assertLessEqual(z+length-1, 5*x << (s+k))
                    for w in range(z, z+length):
                        self.assertNotIn(w, occupied)
                        occupied.add(w)
                        self.assertEqual(first(w), (t+shift.t, d+shift.d))
        # Both inputs have the same anchor 52. The extra ternary digit separates them.
        self.assertNotEqual(interval(12, 3, 4, 2).start, interval(13, 3, 4, 2).start)

    def test_pending(self):
        for x, b, expected in ((27, 110, (1, 0)), (8208, 123, (2028, 9)),
                               (27, 111, (0, 0)), (8208, 124, (1945, 5))):
            late = {i for i in range(1, x+1) if first(i).time > b}
            marked = {i for i in late if i % 8 == 4 and i+1 in late
                      and grow(grow(grow(i))) % 2048 == 0}
            self.assertEqual((len(late), len(marked)), expected)
            self.assertEqual(marked_counts(x, b), expected)
        self.assertEqual(marked_counts(0, 0), (0, 0))

    def test_invalid(self):
        for args in ((1, 3, 4, 0), (1, 3, 4, 2, 0), (1, 3, 4, 6), (1, 3, 5, 2)):
            with self.assertRaises(ValueError):
                interval(*args)
        with self.assertRaises(ValueError):
            pair(0)
        with self.assertRaises(ValueError):
            layer(-1)
        with self.assertRaises(ValueError):
            marked_counts(-1, 100)


if __name__ == "__main__":
    unittest.main()

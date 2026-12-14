"""Independent forward checks for the bounded odd-count comparison."""

from __future__ import annotations

import unittest
from collections import Counter

from verify_contacts import Row, candidates, competitor, rows, walk


def literal(x: int, t: int) -> tuple[int, int, bool]:
    j = 0
    high = True
    for s in range(1, t + 1):
        x, parity = divmod(x, 2)
        if parity:
            x = 3 * x + 2
            j += 1
        high &= 3**j > 2**s
    return x, j, high


def reverse_winner(y: int, budget: int) -> tuple[int, int, int]:
    """Full binary inverse tree up to 2B, including pure halvings."""
    choice = 3**budget, y, 0, 0
    stack = [(y, 0, 0)]
    while stack:
        z, t, j = stack.pop()
        choice = min(choice, (3**(budget - j) << t, z, t, j))
        if t == 2 * budget:
            continue
        stack.append((2 * z, t + 1, j))
        if j < budget and z % 3 == 2:
            stack.append(((2 * z - 1) // 3, t + 1, j + 1))
    return choice[1:]



def depth(x: int) -> int:
    for d in range(10000):
        if x == 1:
            return d
        x = 3 * x + 1 if x % 2 else x // 2
    raise AssertionError("unresolved ordinary trajectory")


class ContactTests(unittest.TestCase):
    def test_lifts_use_actual_parities(self):
        self.assertEqual(walk(5, 3), (2, 1))
        for t in range(13):
            expected = []
            for x in range(1 << t):
                y, j, high = literal(x, t)
                if high:
                    expected.append((x, y, j))
            self.assertEqual(sorted(candidates(t)), expected)

    def test_forward_smallest(self):
        # Exhaust every smaller positive source and every allowed time.
        # With a high target, even the cheapest source occurs by t+2h.
        for t in range(7):
            for h in range(3):
                period = 3**h << t
                cheapest = {}
                for z in range(1, 2 * period):
                    for s in range(t + 2 * h + 1):
                        y, i, _ = literal(z, s)
                        for b in range(i, t + h + 1):
                            cheapest.setdefault((y, b), z)
                for x in range(period, 2 * period):
                    y, j, _ = literal(x, t)
                    won = cheapest[y, j + h] == x
                    for shift in (-1, 0, 1):
                        r = x + shift * period
                        v = y + shift * 3**(j + h)
                        self.assertEqual(literal(r, t)[:2], (v, j))
                        q = competitor(r, v, t, j, h)
                        self.assertEqual(q is None, won, (r, t, h))
                        if q is not None:
                            self.assertEqual(literal(q.source, q.time)[:2], (v, q.odds))
                            self.assertLessEqual(q.odds, j + h)
                            self.assertLessEqual(q.time, t + 2 * h)
                            self.assertLess((3**j << q.time, q.source), (3**q.odds << t, r))

    def test_census(self):
        for b in range(7):
            counts = Counter()
            for y in range(3**b):
                x, t, j = reverse_winner(y, b)
                self.assertLess(x, 3**(b - j) << t)
                self.assertEqual(literal(x, t)[:2], (y, j))
                counts[t, j] += 1
            cells = Counter()
            for t in range(2 * b + 1):
                for r, v, j in candidates(t):
                    if j <= b:
                        for k in range(3**(b - j)):
                            x, y = (k << t) + r, 3**j * k + v
                            if competitor(x, y, t, j, b - j) is None:
                                cells[t, j] += 1
            self.assertEqual(sum(cells.values()), 3**b)
            self.assertEqual(counts, cells)

    def test_date_transfer(self):
        for n in range(100):
            self.assertEqual(literal(64 * n + 15, 6)[:2], (81 * n + 20, 4))
            self.assertEqual(literal(54 * n + 13, 1)[:2], (81 * n + 20, 1))
            self.assertEqual(depth(64 * n + 15), depth(54 * n + 13) + 8)

    def test_maximal_tie(self):
        first, last = 7435082747, 7435082751
        for n in (0, 1, 2, 17):
            x, z = first + (n << 34), last + (n << 34)
            y = 13581056558 + n * 3**22
            for v in (x, z):
                self.assertEqual(literal(v, 34), (y, 22, True))
            self.assertIsNone(competitor(x, y, 34, 22, 0))
            self.assertEqual(competitor(z, y, 34, 22, 0), (x, 34, 22))
            self.assertEqual(depth(x), depth(z))
        self.assertEqual(depth(first), 214)

    def test_joint_comparison(self):
        x, y = 2571, 4340
        self.assertEqual(walk(x, 4), (y, 3))
        self.assertIsNone(competitor(x, y, 4, 3, 0))
        self.assertIsNone(competitor(x, x, 0, 0, 4))
        self.assertEqual(walk(2031, 10), (y, 7))
        self.assertLess(3**3 << 10, 3**7 << 4)
        self.assertIsNotNone(competitor(x, y, 4, 3, 4))
        self.assertEqual((depth(x), depth(2031), depth(y)), (53, 63, 46))

    def test_rows(self):
        self.assertEqual(list(rows(8, 4)), [
            Row(8, 0, 19, 3, 0, 16), Row(8, 1, 57, 25, 0, 32),
            Row(8, 2, 171, 91, 0, 80), Row(8, 3, 513, 273, 0, 240),
            Row(8, 4, 1539, 849, 0, 690)])
        self.assertEqual(list(rows(12, 4))[-1], Row(12, 4, 18306, 12112, 0, 6194))
        for t, h in ((-1, 0), (1, -1)):
            with self.assertRaises(ValueError):
                list(rows(t, h))


if __name__ == "__main__":
    unittest.main()

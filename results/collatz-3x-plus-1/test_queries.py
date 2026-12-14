"""Independent ordinary trajectories and finite endpoint queries."""

from __future__ import annotations

import unittest

from test_residue import first, literal
from verify_delay import Clock
from verify_queries import Block, Request, allowance, block, blocks, by_time, checks, marker, requests
from verify_residue import slot


class QueryTests(unittest.TestCase):
    def test_marker(self):
        self.assertEqual([marker(3, j) for j in range(4)], [3, 8, 4, 1])
        for x in list(range(1, 100)) + [993, 6171, 1723519, 2**80, 2**91 - 1]:
            c = first(x)
            for j in range(c.d + 5):
                y = marker(x, j)
                self.assertEqual(y, literal(4 * x, slot(x, j))[0])
                self.assertEqual(y == 4, j == c.d)
                self.assertEqual(y <= 2, j > c.d)

    def test_requests(self):
        self.assertEqual(list(requests(1, 0)), [Request(0, 0, 1)])
        self.assertEqual(list(requests(2**80, 79)), [])
        for x in (3, 5, 27, 31, 993, 6171, 1394431, 1723519, 2**91 - 1):
            c = first(x)
            history = list(requests(x, c.t + 20))
            self.assertEqual(history[-1], Request(c.d, c.t, 1))
            self.assertEqual(history[:-1], list(requests(x, c.t - 1)))
            for r, following in zip(history, history[1:]):
                y, actual = literal(x, r.time)
                self.assertEqual(y, r.endpoint)
                self.assertLess(r.index, following.index)
                self.assertIn(following.index, (actual, actual - 1))
                self.assertLessEqual(actual, c.d)

    def test_block(self):
        self.assertEqual(block(1), Block(0, 1, 0))
        self.assertEqual(block(27), Block(5, 71, 4))
        for x in range(1, 4097):
            k, y, d = block(x)
            self.assertEqual((y, d), literal(x, k))
            self.assertEqual(block(2 * x), Block(k + 1, y, d))
            self.assertTrue(x <= 1 << k < 2 * x)
            self.assertTrue(3**d < 2 * y <= 2 * 3**d)
            self.assertNotEqual(y % 3, 0)
        self.assertEqual(literal(5, 3)[1], 1)
        self.assertEqual(literal(16, 5), (2, 1))
        self.assertEqual(block(16), Block(4, 1, 0))

    def test_deadline(self):
        for x in list(range(1, 2049)) + [6171, 1394431, 1723519, 2**100, 2**91 - 1]:
            c = first(x)
            self.assertEqual(by_time(x, c.time), c)
            self.assertEqual(by_time(x, c.time + 7), c)
            if c.time:
                self.assertIsNone(by_time(x, c.time - 1))
            limit = allowance(x, c.time)
            self.assertEqual(limit, c.d)
            history = list(blocks(x, checks(limit)))
            self.assertEqual(sum(b.width for b in history), c.t)
            self.assertEqual(sum(b.odd for b in history), c.d)
            self.assertEqual(history[-1].endpoint if history else x, 1)
            if history:
                self.assertLessEqual(c.t, (x - 1).bit_length() +
                                     2 * sum(b.odd for b in history[:-1]))
        self.assertIsNone(allowance(2**80, 79))

    def test_examples(self):
        for x, t, d, count, bound in ((27, 70, 41, 9, 14), (1723519, 349, 207, 20, 50)):
            self.assertEqual(by_time(x, t + d), Clock(t, d))
            self.assertEqual(checks(d), bound)
            self.assertEqual(len(list(blocks(x, bound))), count)
        with self.assertRaises(ValueError):
            by_time(0, 1)
        with self.assertRaises(ValueError):
            marker(1, -1)
        with self.assertRaises(ValueError):
            checks(-1)


if __name__ == "__main__":
    unittest.main()

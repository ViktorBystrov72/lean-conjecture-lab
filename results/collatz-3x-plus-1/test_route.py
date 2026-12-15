"""Checks for the finite constructions in bounded-routing.md."""

from itertools import product
from unittest import TestCase

from verify_route import Block, Route, first, lift, offsets, passes, remaining, routes, window


class TestRoute(TestCase):
    def test_all_offsets(self):
        units = {u for u in range(3**7) if u % 3}
        self.assertEqual(len(units), 1458)
        self.assertEqual(len(units - offsets(3, 4, 44)), 2)
        self.assertEqual(offsets(3, 4, 45), units)
        self.assertEqual(offsets(1, 1, 2), set())
        self.assertEqual(offsets(1, 1, 108), {1})
        self.assertEqual(offsets(1, 1, 109), set())

    def test_all_classes(self):
        for z in (1, 2, 5, 7, 11, 10**21+1):
            table = routes(z, 3, 4, 45)
            self.assertEqual(set(table), set(range(27)))
            for r, (y, word) in table.items():
                self.assertEqual(y % 27, r)
                self.assertEqual(y % 2, 1)
                self.assertGreaterEqual(y, 54*z)
                self.assertEqual(sum(word), 45)
                self.assertEqual(len(word), 4)
                v = z
                for e in word:
                    self.assertTrue(2 <= e <= 108)
                    u, rem = divmod((v << e)-1, 3)
                    self.assertEqual(rem, 0)
                    self.assertGreater(u, v)
                    v = u
                self.assertEqual(v, y)
                self.assertTrue(first(y, z, 45, 4))
        self.assertEqual(routes(1, 3, 4, 45)[0], Route(407224014165, (4, 15, 8, 18)))

    def test_projection(self):
        # Compare the modular table with enumeration without merging.
        for z, d in product((1, 2, 7, 13), range(5)):
            outputs = {}
            for word in product(range(2, 7), repeat=d):
                v = z
                for e in word:
                    u, rem = divmod((v << e)-1, 3)
                    if rem or u <= v:
                        break
                    v = u
                else:
                    outputs.setdefault(sum(word), set()).add(v % 9)
            for t in range(6*d+2):
                self.assertEqual(set(routes(z, 2, d, t, 6)), outputs.get(t, set()))

    def test_equal_edge(self):
        self.assertFalse(routes(1, 3, 1, 2))
        self.assertFalse(first(1, 1, 2, 1))
        self.assertTrue(first(1, 1, 0, 0))
        self.assertEqual(routes(1, 3, 0, 0), {1: Route(1, ())})

    def test_blocks(self):
        for x, size, s, z, t, block in [
            (98, 5, 8, 1, 30, Block(39031394, 38, 8, Route(4116593, (4, 5, 11, 8, 2)))),
            (1680, 8, 16, 1, 40,
             Block(405178287760, 56, 11, Route(4507064389, (8, 20, 5, 3, 4)))),
            (1680, 8, 16, 7, 42,
             Block(11387804976784, 58, 11, Route(126674039125, (10, 6, 4, 12, 10)))),
        ]:
            self.assertEqual(lift(x, size, s, z, 5, t), block)
            self.assertEqual(block.start % (1 << s), x)
            for i in range(size):
                self.assertTrue(first(block.start+i, z, block.time, block.odd))

    def test_window(self):
        self.assertEqual(window(16, 32, 2), (150, 199))
        self.assertEqual(window(16, 32, 4), (350, 399))
        for d, t, z in product(range(9), range(9), range(1, 6)):
            lo, hi = window(d, t, z)
            self.assertEqual(list(range(lo, hi+1)),
                             [x for x in range(1, (z << t)+1)
                              if 0 <= (z << t)-3**d*x < 2**(419*d//210)])

    def test_deadline(self):
        self.assertTrue(passes(2, 0))  # Small windows can be empty.
        self.assertFalse(passes(4, 9))
        for n, b in ((4, 18), (5, 40)):
            self.assertFalse(passes(n, b-1))
            self.assertTrue(passes(n, b))
        self.assertEqual(remaining(4, 16, 32, 0, 2, 0), [160, 176])
        self.assertEqual(remaining(4, 16, 32, 18, 2, 0), [])

    def test_rejections(self):
        for args in ((3, 0, 1, 4), (1, -1, 0, 0), (1, 2, 3, 4, 109)):
            with self.assertRaises(ValueError):
                routes(*args)
        for args in ((98, 5, 7, 1, 5, 30), (98, 5, 8, 1, 1, 2)):
            with self.assertRaises(ValueError):
                lift(*args)
        with self.assertRaises(ValueError):
            remaining(4, 16, 32, 18, 2, 16)

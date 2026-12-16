"""Compare marked binary composition with direct, bounded iteration."""

from itertools import product
import unittest

from verify_delay import Clock
from verify_marked_jump import Block, Repeat, _matches, block, deadline, repeated, search


def literal(x: int, size: int) -> Block:
    odd = bits = 0
    tag = None
    for i in range(size):
        if x % 4 == 0:
            tag = Clock(i, odd)
        if x % 2:
            bits |= 1 << i
            x = 3*x + 1
            odd += 1
        x //= 2
    return Block(x, odd, tag, bits)


def ordinary(x: int) -> Clock:
    t = d = 0
    while x > 1:
        if t + d > 10000:
            raise AssertionError("reference budget exhausted")
        if x % 2:
            x = 3*x + 1
            d += 1
        else:
            x //= 2
            t += 1
    return Clock(t, d)


def first_repeat(x: int) -> tuple[int, Repeat]:
    positions = {}
    odd = 0
    for i in range(10000):
        if x in positions:
            j, a = positions[x]
            return i, Repeat(j, i-j, i-j+odd-a, x)
        positions[x] = i, odd
        if x % 2:
            odd += 1
            x = 3*x+1
        x //= 2
    raise AssertionError("reference budget exhausted")


class MarkedTests(unittest.TestCase):
    def test_summary(self):
        for x in [*range(1, 65), (1 << 601)-1, 3**93 + 1, 4**300]:
            for size in (0, 1, 2, 3, 5, 7, 8, 9, 11, 16, 17, 48, 99, 256):
                want = literal(x, size)
                self.assertEqual(block(x, size, record=True), want)
                self.assertEqual(block(x, size), want._replace(bits=0))

    def test_extra_bit(self):
        for k in range(1, 33):
            a, b = block(1 << k, k, record=True), block(2 << k, k, record=True)
            self.assertEqual(a.bits, b.bits)
            self.assertNotEqual(a.last_four, b.last_four)

    def test_deadline(self):
        for x in range(1, 513):
            c = ordinary(x)
            for budget in (0, max(0, c.time-1), c.time, c.time+1, 2*c.time+3):
                self.assertEqual(deadline(x, budget), c if budget >= c.time else None)
        self.assertEqual(deadline(1 << 4096, 4096), Clock(4096, 0))
        self.assertIsNone(deadline(1 << 4096, 4095))

    def test_correlation(self):
        # Arbitrary bit strings exercise periods other than the trivial one.
        for size in range(2, 9):
            for word in product("01", repeat=size):
                bits = int("".join(reversed(word)), 2)
                for end in range(1, size):
                    length = size-end
                    expected = [i for i in range(end) if word[i:i+length] == word[end:]]
                    self.assertEqual(_matches(bits, length, end), expected)
        for length in (255, 256, 257):
            self.assertEqual(_matches((1 << (length+7))-1, length, 7), list(range(7)))

    def test_first_repetition(self):
        for x in [*range(1, 120), 1 << 140]:
            end, loop = first_repeat(x)
            self.assertIsNone(repeated(x, end-1))
            self.assertEqual(repeated(x, end), loop)
            self.assertEqual(repeated(x, end+11), loop)

    def test_ordinary_budget_and_shortcut_budget(self):
        self.assertEqual(search(1, 0), Clock(0, 0))
        self.assertIsNone(repeated(1, 0))
        self.assertIsNone(search(2, 0))
        self.assertEqual(search(27, 111), Clock(70, 41))
        # A trivial shortcut repeat does not move the ordinary deadline.
        self.assertEqual(repeated(27, 110).period, 2)
        self.assertIsNone(search(27, 110))

    def test_long_initial_run(self):
        x = 11964567888947214024703
        self.assertEqual(ordinary(x), Clock(920, 534))
        self.assertIsNone(deadline(x, 1453))
        self.assertEqual(deadline(x, 1454), Clock(920, 534))
        self.assertEqual(search(x, 2048), Clock(920, 534))

    def test_bad_arguments(self):
        for function in (block, deadline, repeated, search):
            for args in ((0, 0), (-1, 12), (1, -1)):
                with self.assertRaises(ValueError):
                    function(*args)


if __name__ == "__main__":
    unittest.main()

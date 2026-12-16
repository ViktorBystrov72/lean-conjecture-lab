"""Finite-grid comparisons, including misses and restarted searches."""

from fractions import Fraction
import unittest

from verify_delay import Clock
from verify_marked_jump import block, first_in_block
from verify_quarter_grid import State, advance, initial_run, listed, phase, rows, solve


def direct(s: State, length: int) -> Clock | State:
    i, a, y = s
    for j in range(length+1):
        if y == 1:
            return Clock(i+j, a)
        if j == length:
            return State(i+j, a, y)
        if y & 1:
            y = 3*y+1
            a += 1
        y //= 2
    raise AssertionError("unreachable")


class QuarterTests(unittest.TestCase):
    def test_marked_endpoint(self):
        for x in range(1, 131):
            for length in (0, 1, 2, 3, 5, 8, 17, 57, 137):
                want = direct(State(0, 0, x), length)
                self.assertEqual(advance(State(0, 0, x), length), want)
                self.assertEqual(first_in_block(x, length, block(x, length)),
                                 want if isinstance(want, Clock) else None)

    def test_closed_run(self):
        for x in [*range(2, 200), 2**401-1, (51 << 330)-1]:
            for limit in (0, 5, 300, 600):
                root = initial_run(x, limit)
                self.assertEqual(direct(State(0, 0, x), root.i), root)
                self.assertEqual(root.i, root.a)
                self.assertTrue(root.i == limit or root.y % 2 == 0)
        self.assertEqual(initial_run(1, 10), State(0, 0, 1))

    def test_interval(self):
        for root in (State(0, 0, 32), State(3, 2, 9), State(6, 3, 17)):
            self.assertEqual(list(rows(root, 0, 4)), [root])
            for k in range(1, 7):
                for h in (0, 1, 2, 4, 13, 24):
                    expected = []
                    for d in range(k+1):
                        q = Fraction((4*root.y+1)*3**d, 1 << k)
                        for y in range(max(1, int(q)//4-2), int(q)//4+10):
                            s = State(root.i+k, root.a+d, y)
                            ok = (0 <= 4*y+1-q <= h and (s.a == 0 or y % 3 != 0))
                            self.assertEqual(listed(root, s, h), ok)
                            if ok:
                                expected.append(s)
                    self.assertEqual(list(rows(root, k, h)), expected)

    def test_first_unlisted(self):
        for x in (2, 3, 6, 17, 27, 56, 159, 6171):
            for jump, h in ((1, 0), (3, 4), (7, 15), (18, 7)):
                s = start = State(9, 0, x)
                length = 32
                while s.i < length:
                    s = direct(s, min(jump, length-s.i))
                    if isinstance(s, Clock) or not listed(start, s, h):
                        break
                for lazy in (False, True):
                    end, count = phase(start, length, jump, h, lazy=lazy)
                    self.assertEqual(end, s)
                    self.assertGreater(count, 0)

    def test_total(self):
        for x in range(1, 61):
            for horizon, jump, h in ((0, 2, 7), (7, 1, 0), (13, 5, 4), (25, 9, 8)):
                want = direct(State(0, 0, x), horizon)
                for calibrate in (True, False):
                    full = solve(x, horizon, jump, h, calibrate=calibrate)
                    lazy = solve(x, horizon, jump, h, lazy=True, calibrate=calibrate)
                    self.assertEqual(full.clock, want if isinstance(want, Clock) else None)
                    self.assertEqual(full._replace(blocks=lazy.blocks), lazy)
                    self.assertEqual(lazy.blocks, lazy.path)
                    self.assertLessEqual(lazy.blocks, full.blocks)

    def test_long_and_short(self):
        x = 11964567888947214024703
        result = solve(x, 1024, 122, 14)
        self.assertEqual(result.clock, Clock(920, 534))
        self.assertEqual(result.initial, 50)
        self.assertEqual(result.centers, (172,))
        self.assertEqual(result.path, 8)
        self.assertGreater(result.blocks, result.path)
        self.assertEqual(solve(x, 1024, 122, 14, lazy=True).clock, result.clock)
        self.assertIsNone(solve(x, 919, 122, 14, lazy=True).clock)
        self.assertGreater(len(solve(x, 920, 122, 13, lazy=True).centers), 1)
        self.assertEqual(solve(x, 920, 8, 256, lazy=True, calibrate=False).centers,
                         (50, 106, 138, 162, 226, 562))
        self.assertEqual(solve(27, 70, 5, 0).clock, Clock(70, 41))
        self.assertIsNone(solve(27, 69, 5, 0).clock)

    def test_errors(self):
        for args in ((0, 10, 2, 4), (2, -1, 2, 1), (1, 2, 0, 1), (9, 3, 3, -4)):
            with self.assertRaises(ValueError):
                solve(*args)
        s = State(0, 0, 2)
        with self.assertRaises(ValueError):
            phase(s, 0, 1, 2)
        with self.assertRaises(ValueError):
            list(rows(s, -1, 2))


if __name__ == "__main__":
    unittest.main()

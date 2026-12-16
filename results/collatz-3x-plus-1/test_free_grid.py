"""Check the adaptive centers and their optimality by independent interval DP."""

from fractions import Fraction
import unittest

from verify_delay import Clock
from verify_free_grid import Plan, rows, solve
from verify_quarter_grid import State


def direct(x: int, horizon: int, jump: int, h: int):
    """Build all constraint intervals from literal shortcut steps."""
    boxes = {}
    a = i = 0
    while i < horizon and x != 1:
        if i % jump == 0:
            u = Fraction(1 << i, 3**a)
            boxes[i] = ((4*x+1-h)*u, (4*x+1+h)*u)
        if x % 2:
            x = 3*x+1
            a += 1
        x //= 2
        i += 1
    return (Clock(i, a) if x == 1 else None), boxes


def optimum(boxes) -> int:
    """Minimize over all last segments, independently of the greedy test."""
    intervals = list(boxes.values())
    costs = [0]
    for j, (lo, hi) in enumerate(intervals):
        best = j+1
        for i in range(j, -1, -1):
            lo = max(lo, intervals[i][0])
            hi = min(hi, intervals[i][1])
            if lo <= hi:
                best = min(best, 1+costs[i])
        costs.append(best)
    return max(0, costs[-1]-1)


class FreeGridTests(unittest.TestCase):
    def check_plan(self, x, horizon, jump, h, full=True):
        goal, boxes = direct(x, horizon, jump, h)
        lazy = solve(x, horizon, jump, h, lazy=True)
        self.assertEqual(goal, lazy.clock)
        self.assertEqual(lazy.blocks, lazy.path)
        self.assertEqual(len(lazy.cuts), optimum(boxes))
        previous = 0
        for i, j in lazy.cuts:
            self.assertLessEqual(previous, i)
            self.assertLess(i, j)
            self.assertLess(boxes[i][1], boxes[j][0])
            previous = j
        segment = []
        for i, bounds in boxes.items():
            if any(j == i for _, j in lazy.cuts):
                segment.clear()
            segment.append(bounds)
            self.assertLessEqual(max(a for a, _ in segment), min(b for _, b in segment))
        if h <= 3:
            self.assertEqual(lazy.shifts, ())
        if full:
            parallel = solve(x, horizon, jump, h)
            self.assertGreaterEqual(parallel.blocks, lazy.blocks)
            self.assertEqual(lazy, parallel._replace(blocks=lazy.blocks))
        return lazy

    def test_all_partitions(self):
        for x in range(1, 64):
            for jump, h in ((1, 0), (1, 2), (2, 3), (3, 4), (3, 8), (5, 13)):
                self.check_plan(x, 19, jump, h)

    def test_clipping(self):
        for jump in (1, 3, 7, 19):
            for h in (1, 3, 5, 10, 20, 40):
                self.check_plan(27, 80, jump, h, full=jump > 1)
        x = 11964567888947214024703
        plan = self.check_plan(x, 1024, 122, 14)
        self.assertEqual(plan.clock, Clock(920, 534))
        self.assertTrue(plan.shifts or plan.cuts)
        self.assertIsNone(self.check_plan(x, 919, 122, 14, full=False).clock)
        self.check_plan(x, 920, 8, 256, full=False)

    def test_rows(self):
        start = State(1, 1, 17)
        for center in (Fraction(47, 2), Fraction(124, 3)):
            for d in (1, 2, 4):
                for h in (0, 2, 3, 4, 9, 21):
                    expected = []
                    for a in range(1, 2+d):
                        v = center * Fraction(3**a, 1 << (d+1))
                        for y in range(1, 150):
                            if y % 3 and -min(3, h) <= 4*y+1-v <= h:
                                expected.append(State(1+d, a, y))
                    self.assertEqual(list(rows(start, d, center, h)), expected)

    def test_boundaries(self):
        self.assertEqual(solve(2, 0, 2, 1), Plan(None, (), (), 0, 0))
        self.assertEqual(solve(1, 0, 2, 1), Plan(Clock(0, 0), (), (), 0, 0))
        for x in (2, 3, 5, 8, 15, 55):
            for stop in range(11):
                self.check_plan(x, stop, 5, 3)
        for args in ((0, 4, 1, 1), (1, -1, 1, 1), (3, 1, 0, 1), (3, 1, 1, -1)):
            with self.assertRaises(ValueError):
                solve(*args)


if __name__ == "__main__":
    unittest.main()

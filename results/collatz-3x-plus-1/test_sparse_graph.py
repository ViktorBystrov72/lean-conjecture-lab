"""Compare the strip generator, the independent links and direct trajectories."""

import unittest

from verify_delay import Clock
from verify_sparse_graph import (State, candidate, crossing_link, eighth, level,
                                 link, solve, states)


def direct_edge(x: int, s: State, budget: int, width: int, jump: int):
    i, a, y = s
    for j in range(min(jump, budget-i)+1):
        if y == 1:
            return Clock(i+j, a)
        if j and y == candidate(x, i+j, a, width, jump):
            return State(i+j, a, y)
        if y % 2:
            a += 1
            y = 3*y + 1
        y //= 2
    return None


def literal(x: int, budget: int) -> Clock | None:
    d = 0
    for t in range(budget+1):
        if x == 1:
            return Clock(t, d)
        if x % 2:
            x = 3*x + 1
            d += 1
        x //= 2
    return None


class SparseTests(unittest.TestCase):
    def test_bisected_links(self):
        for x, budget, w, jump in [(27, 70, 8, 256), (3, 2, 0, 160),
                                   (1 << 600, 600, 600, 175),
                                   (2**405-1, 540, 540, 192),
                                   ((2**410-1)//3, 410, 410, 256)]:
            root = State(0, 0, x)
            self.assertEqual(level(x, root), 0)
            current = root
            while True:
                target = crossing_link(x, current, budget, w, jump)
                if not isinstance(target, State):
                    break
                self.assertGreater(target.i, current.i)
                self.assertLessEqual(target.i-current.i, jump)
                self.assertEqual(candidate(x, target.i, target.a, w, jump), target.y)
                y, a = current.y, current.a
                for i in range(current.i, target.i):
                    before = State(i, a, y)
                    self.assertNotEqual(y, 1)
                    if y % 2:
                        a += 1
                        y = 3*y+1
                    y //= 2
                self.assertEqual((y, a), (target.y, target.a))
                period = jump//4
                threshold = level(x, target)//period*period
                self.assertLess(level(x, before), threshold)
                self.assertGreaterEqual(level(x, target), threshold)
                self.assertLess(level(x, current), threshold)
                current = target
            if target is not None or x.bit_count() == 1 or budget <= jump:
                self.assertEqual(target, literal(x, budget))

    def test_crossing_modes(self):
        for x, budget, width, jump in [(1, 0, 0, 160), (2, 1, 1, 160),
                                       (27, 70, 8, 256), (27, 69, 8, 256),
                                       (1 << 220, 220, 220, 160),
                                       ((2**260-1)//3, 260, 260, 160)]:
            full = solve(x, budget, width, jump, crossing=True)
            lazy = solve(x, budget, width, jump, crossing=True, lazy=True)
            self.assertEqual(full.clock, literal(x, budget))
            self.assertEqual(full.clock, lazy.clock)
            self.assertEqual(full.links, lazy.links)
            self.assertLessEqual(lazy.states, full.states)
        with self.assertRaises(ValueError):
            level(5, State(0, 0, 1))

    def test_crossing_overshoot(self):
        for x in range(1, 270):
            for horizon in (1, 70, 160):
                result = solve(x, horizon, 0, 160, lazy=True, crossing=True)
                self.assertEqual(result.clock, literal(x, horizon))

    def test_root_table(self):
        for e in range(25, 65):
            q = eighth(e)
            self.assertLessEqual(q**8, 1 << e)
            self.assertLess(1 << e, (q+1)**8)
            self.assertLessEqual(q, 256)

    def test_strips(self):
        for x, horizon, w, jump in [(27, 0, 0, 160), (3, 35, 90, 165),
                                     (49, 92, 10, 200), (1, 105, 32, 501),
                                     (2**167+11, 151, 4, 2048)]:
            expected = []
            period = jump // 4
            for i in range(horizon+1):
                for a in range(i+1):
                    if abs(2*a-i) > w:
                        continue
                    for e in range(25, 65):
                        if (e + 7*i - 32 - 12*a) % period == 0:
                            y = ((16*x*3**a >> i) + eighth(e) - 1)//16
                            if y:
                                expected.append(State(i, a, y))
            actual = list(states(x, horizon, w, jump))
            self.assertCountEqual(actual, expected)
            self.assertIn(State(0, 0, x), actual)
            for i, a, y in actual:
                self.assertEqual(candidate(x, i, a, w, jump), y)

    def test_independent_links(self):
        for x, horizon, w, jump in [(7, 27, 3, 160), (13, 50, 1, 200),
                                     (2**160-1, 191, 3, 160), (27, 157, 6, 605)]:
            for s in states(x, horizon, w, jump):
                self.assertEqual(link(x, s, horizon, w, jump),
                                 direct_edge(x, s, horizon, w, jump), (x, s))

    def test_composition(self):
        for x, t, w, jump in [(1, 0, 1, 160), (2, 0, 0, 160), (2, 1, 1, 160),
                              (27, 69, 6, 160), (27, 70, 6, 160),
                              (159, 60, 19, 800), (2**301, 201, 1, 160),
                              (2**245, 245, 7, 224)]:
            full = solve(x, t, w, jump)
            lazy = solve(x, t, w, jump, lazy=True)
            self.assertEqual(full.clock, lazy.clock)
            self.assertEqual(full.links, lazy.links)
            self.assertLessEqual(lazy.states, full.states)
            if full.clock is not None or t <= jump:
                self.assertEqual(full.clock, literal(x, t))

    def test_local_first(self):
        for x in range(1, 270):
            for horizon in (15, 159):
                self.assertEqual(solve(x, horizon, 0, 160, lazy=True).clock,
                                 literal(x, horizon))

    def test_decline_and_success(self):
        x = (2**410-1)//3
        self.assertIsNone(solve(x, 410, 0, 256, lazy=True).clock)
        self.assertIsNone(solve(x, 409, 410, 256, lazy=True).clock)
        answer = solve(x, 410, 410, 256, lazy=True)
        self.assertEqual(answer.clock, Clock(410, 1))
        self.assertGreater(answer.links, 1)

    def test_bad_arguments(self):
        for args in [(0, 1, 1, 160), (1, -1, 1, 160), (1, 3, -1, 160), (1, 0, 0, 159)]:
            with self.assertRaises(ValueError):
                solve(*args)
        for e in [24, 65]:
            with self.assertRaises(ValueError):
                eighth(e)


if __name__ == "__main__":
    unittest.main()

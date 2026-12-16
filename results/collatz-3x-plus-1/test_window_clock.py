"""Independent shortcut, window and exhaustive path checks."""

from fractions import Fraction
import unittest

from verify_delay import Clock
from verify_window_clock import Frame, State, frame, least_radius, realize, solve


def direct(x, horizon, h):
    boxes = []
    a = i = 0
    while x != 1 and i < horizon:
        unit = Fraction(1 << i, 3**a)
        boxes.append(((4*x+1-h)*unit, (4*x+1+h)*unit))
        a += x & 1
        x = (3*x+1)//2 if x & 1 else x//2
        i += 1
    return (Clock(i, a) if x == 1 else None), boxes


def path_cost(boxes, jump):
    # Enumerate all paths, and all choices of cuts on each, without
    # using the interval formula for the union of a window.
    def go(i, interval):
        if i+jump >= len(boxes):
            return 0
        best = len(boxes)
        for j in range(i+1, i+jump+1):
            p, q = boxes[j]
            if interval is None:
                best = min(best, go(j, (p, q)))
            else:
                l, r = interval
                if max(l, p) <= min(r, q):
                    best = min(best, go(j, (max(l, p), min(r, q))))
                best = min(best, 1+go(j, (p, q)))
        return best
    return go(0, None)


class WindowTests(unittest.TestCase):
    def verify(self, x, horizon, jump, h, exhaustive=False):
        clock, b = direct(x, horizon, h)
        plan = solve(x, horizon, jump, h)
        self.assertEqual(plan.clock, clock)
        dates = realize(x, horizon, jump, h, plan)
        self.assertEqual(dates[0], 0)
        self.assertEqual(dates[-1], len(b))
        self.assertTrue(all(0 < j-i <= jump for i, j in zip(dates, dates[1:])))
        windows = [
            (min(l for l, _ in b[i+1:i+jump+1]), max(r for _, r in b[i+1:i+jump+1]))
            for i in range(len(b)-jump)
        ]
        self.assertEqual(bool(windows), bool(plan.phases))
        for i, j in plan.conflicts:
            self.assertIn(j, dates)
            self.assertLess(i, j)
            self.assertLess(windows[i][1], windows[j][0])
        for phase, end in zip(plan.phases, [p.start for p in plan.phases[1:]]+[len(windows)]):
            self.assertLessEqual(phase.start, phase.witness)
            self.assertLess(phase.witness, end)
            self.assertEqual(phase.center, windows[phase.witness][1])
            self.assertTrue(all(l <= phase.center <= r
                                for l, r in windows[phase.start:end]))
            for i, j in zip(dates, dates[1:-1]):
                if phase.start <= i < end:
                    self.assertLessEqual(b[j][0], phase.center)
                    self.assertLessEqual(phase.center, b[j][1])
        if exhaustive:
            self.assertEqual(len(plan.conflicts), path_cost(b, jump))
        return plan, dates

    def test_all_short_paths(self):
        for x in range(1, 48):
            for jump in (1, 2, 3, 4):
                for h in (1, 3, 4, 9):
                    self.verify(x, 8, jump, h, exhaustive=True)

    def test_long_paths(self):
        for x in (27, 159, 6171, 2**150-1, 2**154):
            for jump in (1, 3, 7, 27):
                for h in (1, 2, 4, 11, 79):
                    self.verify(x, 157, jump, h)

    def test_frame(self):
        for x in (3, 5, 10, 27, 159):
            for span in (1, 2, 3, 4, 8, 13):
                view = frame(State(0, 0, x), 32, span)
                c, b = direct(x, 32, 5)
                if c and c.t <= span:
                    self.assertEqual(view, c)
                else:
                    self.assertIsInstance(view, Frame)
                    lo, hi = view.limits(5)
                    self.assertEqual(
                        [(Fraction(p, view.scale), Fraction(q, view.scale))
                         for p, q in zip(lo, hi)], b[1:span+1])

    def test_example(self):
        x = 11964567888947214024703
        h, best = least_radius(x, 1024, 122)
        self.assertEqual(h, 10)
        p, dates = self.verify(x, 1024, 122, h)
        self.assertEqual(best, p)
        self.assertEqual(best.clock, Clock(920, 534))
        self.assertEqual(dates, (0, 110, 209, 306, 427, 538, 652, 768, 890, 920))
        self.assertTrue(self.verify(x, 1024, 122, h-1)[0].conflicts)
        self.assertIsNone(self.verify(x, 919, 122, h)[0].clock)

    def test_edges(self):
        for x in (1, 2, 4, 8, 19):
            for horizon in range(9):
                for jump in (1, 2, 11):
                    self.verify(x, horizon, jump, 1)
        for args in ((0, 1, 1, 1), (1, -1, 1, 1), (3, 0, 0, 1), (3, 1, 1, 0)):
            with self.assertRaises(ValueError):
                solve(*args)


if __name__ == "__main__":
    unittest.main()

import unittest
from fractions import Fraction

from verify_linear import DOWN, UP, Label, Seed, decrease, delay, distances, first, place, score


def trace(t, x):
    j = 0
    yield j, x
    for _ in range(t):
        if x % 2:
            x = 3*x+1
            j += 1
        x //= 2
        yield j, x


def grow(t, x):
    yield x
    for _ in range(t):
        x = 3*x+(x & -x)
        yield x


class LinearTests(unittest.TestCase):
    def test_minima(self):
        self.assertEqual(first(1, 5), [(3, 4), (5, 5)])
        self.assertEqual(first(2, 11), [(11, 388), (11, 945), (8, 98), (8, 99)])
        row = first(3, 18)
        self.assertEqual(row, [(15, 1680), (15, 1681), (16, 10642), (16, 10643),
                               (17, 7092), (18, 15277), (18, 1494), (18, 156591)])
        for r, (t, x) in enumerate(row):
            self.assertEqual(x % 8, r)
            for shift in (0, 17):
                path = [list(trace(t, x+i+(shift << t))) for i in range(8)]
                self.assertEqual(len({p[-1] for p in path}), 1)
                self.assertGreater(len({p[-2] for p in path}), 1)

    def test_period_search(self):
        # Check actual integers, including intervals that cross a period.
        for n in (1, 2, 3):
            width = 1 << n
            result = [None]*width
            for t in range(12):
                last = [list(trace(t, x))[-1] for x in range((1 << t)+width)]
                for x in range(1 << t):
                    if len(set(last[x:x+width])) == 1 and result[x % width] is None:
                        result[x % width] = Seed(t, x)
                self.assertEqual(result, first(n, t))

    def test_grid(self):
        for seed, t, width, m in [(0, 0, 1, 1), (98, 8, 2, 4),
                                  (1680, 16, 6, 3), (156591, 18, 1, 8)]:
            for h in (0, 5, 29):
                for low in (0, 3**(t+2)-1, 10**60):
                    for r in range(m):
                        x, head, label = place(seed, t, width, low, h, m, r)
                        self.assertEqual(x % m, r)
                        self.assertLessEqual(low, x)
                        self.assertLess(x+width-1, low+27*3**h*6**t)
                        self.assertLess(x+width-1, head*3**(t+2)+2*(1 << t))
                        self.assertGreaterEqual(head, 3**h << t)
                        binary = [z >> t for z in grow(t+4, x)]
                        self.assertGreaterEqual(min(binary), 1 << h)
                        for i in range(width):
                            orbit = list(trace(t, x+i))
                            self.assertEqual(label, orbit[-1])
                            self.assertEqual(binary, [z >> t for z in grow(t+4, x+i)])
                            for j, (k, z) in enumerate(orbit):
                                q = z // 3**(k+t+2)
                                self.assertEqual(q, head >> j)
                                self.assertGreaterEqual(q, 3**h)

    def test_example(self):
        self.assertEqual(place(1680, 16, 6, 10**6, 5, 3, 2),
                         (6169767755056784, 15925249, (6, 68630381674750)))

    def test_distance(self):
        self.assertEqual(delay(0), 2)
        for j in range(1, 257):
            diff = 3**j-1
            self.assertEqual(1 << delay(j), diff & -diff)
        for g in (0, 1, 2, 17, 128):
            table = distances(g)
            self.assertEqual(table[0], 0)
            self.assertEqual(table[g+1], table[g])
            for j in range(1, g+1):
                self.assertGreater(table[j], table[j-1])
                self.assertEqual(table[j]-DOWN*table[j-1]-UP*table[j+1],
                                 2+4*(delay(j-1)+delay(j+1)))

    def test_drift(self):
        table = distances(8)
        self.assertEqual(decrease(table, Label(0, 2), Label(2, 2)), Fraction(999999, 500000))
        self.assertEqual(decrease(table, Label(0, 2), Label(2, 3)), Fraction(4000001, 500000))
        for a in (0, 1, 10):
            for x in range(9):
                for y in range(9):
                    row = Label(a, x)
                    self.assertEqual(score(table, row, Label(a, y)), 0)
                    for gap in range(1, 9):
                        pivot = Label(a+gap, y)
                        self.assertGreaterEqual(decrease(table, row, pivot), 1)

    def test_invalid(self):
        for n, t in [(0, 8), (1, -1)]:
            with self.assertRaises(ValueError):
                first(n, t)
        for seed, t, w, m in [(0, 4, 2, 1), (4, 3, 2, 2), (4, 3, 1, 0),
                              (1, 1, 3, 1), (4, 3, 0, 1)]:
            with self.assertRaises(ValueError):
                place(seed, t, w, 0, 0, m, 0)
        for gap in (0, 3):
            with self.assertRaises(ValueError):
                decrease(distances(2), Label(0, 3), Label(gap, 4))


if __name__ == "__main__":
    unittest.main()

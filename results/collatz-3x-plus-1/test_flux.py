"""Check the inverse forest against forward iteration and the deficit formula."""

import unittest
from fractions import Fraction as Q

from verify_flux import Path, evaluate, exits, paths
from verify_flux_bands import Band, Point, bands, peak


def forward(bound):
    profile = [Q(0)] * (bound + 1)
    forest = {}
    for start in range(1, bound + 1):
        x, time, three = start, 0, 1
        seen = set()
        while x <= bound and x not in seen:
            seen.add(x)
            mass = Q(three**2, 4**time * x * (x + 1))
            profile[x] = max(profile[x], mass)
            last = x
            if x % 2:
                x = (3 * x + 1) // 2
                three *= 3
            else:
                x //= 2
            time += 1
        if x > bound:
            forest.setdefault(last, set()).add(Path(start, time, three))
    return profile, forest


def supply(x):
    return Q(1, x * (x + 1))


def price(profile):
    bound = len(profile) - 1
    top = 2 * bound + 1
    update = [Q(0)] + [supply(y) for y in range(1, top + 1)]
    for x in range(1, bound + 1):
        y = (3 * x + 1) // 2 if x % 2 else x // 2
        discount = 1 - Q(1, 2 * y + (0 if x % 2 else 2))
        update[y] = max(update[y], discount * profile[x])
    extended = profile + [Q(0)] * (top - bound)
    return Q(1, top + 1) + sum(max(0, a - b) for a, b in zip(update, extended))


class FluxTests(unittest.TestCase):
    def test_forest_and_price(self):
        previous = None
        for bound in range(160):
            profile, forest = forward(bound)
            result = evaluate(bound)
            self.assertEqual(result.trees, len(forest))
            self.assertEqual(result.vertices, sum(map(len, forest.values())))
            self.assertLessEqual(result.vertices, bound)
            self.assertEqual(result.lower, result.upper)
            self.assertEqual(result.upper, price(profile))
            if previous is not None:
                self.assertLess(result.upper, previous)
            previous = result.upper
            entries = {(bound + 1, bound + 1): supply(bound + 1)}
            for last, starts in forest.items():
                y = (3 * last + 1) // 2
                for start, time, three in starts:
                    entries[start, y] = Q(three**2, 4**time * y * (y + 1))
            self.assertEqual(result.crest, max(entries.values()))
            self.assertEqual(entries[result.source, result.target], result.crest)
            self.assertEqual(result.least, min(x for x, y in entries))
            self.assertLessEqual(result.crest, supply(result.least))
            self.assertLessEqual(result.crest, result.upper)
            self.assertLessEqual(result.upper, Q(1, result.least))
            for tree in exits(bound):
                expected = forest.pop(tree.last)
                self.assertEqual(set(paths(bound, tree.last)), expected)
                self.assertEqual(tree.size, len(expected))
                self.assertEqual(tree.least, min(p.start for p in expected))
                best = max(expected, key=lambda p: (Q(p.three, 2**p.steps), -p.start))
                self.assertEqual(tree.champion, best)
                self.assertGreater(tree.extra(), 0)
            self.assertFalse(forest)

    def test_rounding(self):
        for bound in (0, 1, 2, 7, 27, 64, 100, 257, 999):
            exact = evaluate(bound)
            optimum = exact.upper
            for bits in (0, 5, 12, 84):
                result = evaluate(bound, bits)
                self.assertEqual(result[4:], exact[4:])
                self.assertLessEqual(result.lower, optimum)
                self.assertLessEqual(optimum, result.upper)
                self.assertLessEqual(result.upper - result.lower, Q(result.trees + 1, 2**bits))

    def test_examples(self):
        for bound, expected in [(0, 1), (1, Q(17, 24)), (2, Q(1, 3)),
                                (5, Q(257, 1152)), (7, Q(2419, 12672))]:
            self.assertEqual(evaluate(bound).upper, expected)

        self.assertEqual(evaluate(5)[4:], (Q(9, 128), 3, 8, 3))

    def test_bands(self):
        intervals = list(bands(27))
        self.assertEqual([b.source for b in intervals], [1, 3, 7, 15, 27])
        self.assertEqual(intervals[-1], Band(80, 27, Point(4616, 45, 3**33)))
        first = 0
        for band in intervals:
            self.assertEqual(band.lower, first)
            last = band.top.last_rival()
            self.assertLess(supply(last + 1), band.top.mass())
            self.assertLessEqual(band.top.mass(), supply(last))
            for low, point in band.crossings():
                self.assertEqual(low, first)
                self.assertLess(low, point.value)
                for cutoff in {low, point.value - 1, (low + point.value) // 2}:
                    result = evaluate(cutoff, 32)
                    self.assertEqual(result[4:], (point.mass(), band.source,
                                                  point.value, band.source))
                first = point.value
            self.assertEqual(first, band.top.value)
        self.assertEqual(first, 4616)

    def test_band_failures(self):
        with self.assertRaisesRegex(RuntimeError, "start 27"):
            peak(27, 58)
        self.assertEqual(peak(27, 59).value, 4616)
        with self.assertRaisesRegex(RuntimeError, "cannot exclude 28"):
            Band(0, 27, peak(27, 59)).check_rivals(59)
        with self.assertRaises(ValueError):
            list(bands(0))
        with self.assertRaises(ValueError):
            peak(1, 0)

    def test_inputs(self):
        for bound, last in [(0, 1), (5, 3), (6, 6), (9, 11), (3, 0)]:
            with self.assertRaises(ValueError):
                list(paths(bound, last))
        with self.assertRaises(ValueError):
            evaluate(-1)
        with self.assertRaises(ValueError):
            list(exits(-1))
        with self.assertRaises(ValueError):
            evaluate(12, -1)


if __name__ == "__main__":
    unittest.main()

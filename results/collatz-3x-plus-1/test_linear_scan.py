"""Check the forward scan against inverse paths to the odd targets."""

import unittest
from fractions import Fraction
from functools import lru_cache

from verify_linear_scan import amount, first_empty, scan


@lru_cache(maxsize=None)
def shortest(d, y):
    """Reverse d odd steps. Only y mod 3**d matters for integrality."""
    if d == 0:
        return 0
    assert y % 3
    best = None
    gap = 2 if y % 3 == 1 else 1
    while best is None or gap + d - 1 < best:
        previous = ((y << gap) - 1) // 3
        # Of two consecutive choices at least one predecessor is a unit
        # modulo three, since the next predecessor is 4*previous + 1.
        if d == 1 or previous % 3:
            cost = gap + shortest(d - 1, previous % 3**(d - 1))
            best = cost if best is None else min(best, cost)
        gap += 2
    return best


def direct_image(x, depth):
    time = 0
    while depth or x % 2 == 0:
        if x % 2:
            x = 3 * x + 1
            depth -= 1
        x //= 2
        time += 1
    return x << time


class ScanTests(unittest.TestCase):
    def test_targets(self):
        total = groups = 0
        for d in range(1, 11):
            three = 3**d
            row = [y << shortest(d, y) for y in range(1, three, 2) if y % 3]
            total += len(row)
            for k in range(1, d + 1):
                limit = 1 << k
                expected = sorted(z for z in row if z < three * limit)
                self.assertNotIn(three * limit, row)
                self.assertEqual(sorted(scan(d, limit)), expected)
                self.assertEqual(amount(d, k), sum(Fraction(three, z) for z in expected))
                groups += len(expected)
        self.assertEqual((total, groups), (29524, 504))

    def test_fibers(self):
        for d in range(10):
            for limit in (1, 2, 5, 13, 17, 53, 82, 151):
                starts = {}
                for x in range(1, limit):
                    z = direct_image(x, d)
                    if z < 3**d * limit:
                        starts.setdefault(z, []).append(x)
                expected = {z: min(xs) for z, xs in starts.items() if all(x % 2 for x in xs)}
                self.assertEqual(scan(d, limit), expected)
        self.assertNotIn(16, scan(1, 8))  # 4 and 5 meet
        self.assertEqual(scan(5, 1024)[232448], 953)  # 953 and 955 meet
        self.assertEqual(amount(3, 3), Fraction(459, 832))

    def test_first_empty(self):
        for limit in range(1, 81):
            expected = next((d for d in range(1, 51) if not scan(d, limit)), None)
            self.assertEqual(first_empty(limit, 50), expected)
        for k, d in enumerate([3, 5, 8, 10, 41, 44, 46, 49, 54, 66, 68, 85, 97, 102], 1):
            self.assertIsNone(first_empty(1 << k, d - 1))
            self.assertEqual(first_empty(1 << k, d), d)

    def test_invalid_bounds(self):
        for f, a, b in [(amount, 1, -1), (scan, -1, 2), (scan, 1, 0),
                        (first_empty, 0, 1), (first_empty, 2, 0)]:
            with self.assertRaises(ValueError):
                f(a, b)


if __name__ == "__main__":
    unittest.main()

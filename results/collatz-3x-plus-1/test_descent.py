"""Compare the certificate with backward continuation counts and direct orbits."""

import unittest
from fractions import Fraction as Q

from verify_descent import Certificate, counts, evaluate, survivors


def backward(n):
    row = [int(3**d >= 2**n) for d in range(n + 1)]
    for j in range(n - 1, -1, -1):
        row = [row[d] + row[d + 1] if 3**d >= 2**j else 0 for d in range(j + 1)]
    return row[0]


def stays(x, t):
    y = x
    for _ in range(t):
        y = y // 2 if y % 2 == 0 else 3 * (y // 2) + 2
        if y < x:
            return False
    return True


def block(j, t):
    return sum(stays(x, t) for x in range(max(2, 2**j), 2**(j + 1)))


def score(k, n, t):
    return sum(Q(block(j, t) if j < k else backward(j), 4**j)
               for j in range(n)) + 2 * Q(31, 64)**n


class DescentTests(unittest.TestCase):
    def test_counts(self):
        self.assertEqual(counts(72), [backward(j) for j in range(73)])
        self.assertEqual(counts(20)[-1], 27328)
        for j, h in enumerate(counts(12)):
            for start in (2**j, 3**j + 1, 2**j + 17):
                self.assertEqual(h, sum(stays(start + i, j) for i in range(2**j)))

    def test_lifts(self):
        for t in [*range(16), 25, 58, 59, 97, 150]:
            self.assertEqual(survivors(14, t), [block(j, t) for j in range(14)])
        self.assertTrue(stays(27, 58))
        self.assertFalse(stays(27, 59))

    def test_score(self):
        for n in range(10):
            for k in range(n + 1):
                for t in (0, 1, 5, 9, 30, 60):
                    a = evaluate(k, n, t)
                    q = score(k, n, t)
                    self.assertEqual(a.denominator, 64**n)
                    self.assertEqual(a.units, q * 64**n)
                    if a.b is None:
                        self.assertGreaterEqual(q, 1)
                        self.assertEqual(a.last(), 0)
                    else:
                        self.assertLess(q, Q(1, 4**a.b))
                        self.assertGreaterEqual(q, Q(1, 4**(a.b + 1)))
                        self.assertEqual(a.last(), 2**(a.b + 1) - 1)

    def test_monotonicity(self):
        def value(k, n, t):
            a = evaluate(k, n, t)
            return Q(a.units, a.denominator)

        for n in range(14):
            self.assertGreater(value(n, n, n), value(n + 1, n + 1, n + 1))
            for k in range(n + 1):
                q = value(k, n, k + 1)
                self.assertGreater(q, value(k, n + 1, k + 1))
                self.assertGreaterEqual(q, value(k, n, k + 2))
                if k < n:
                    self.assertGreaterEqual(q, value(k + 1, n, k + 1))

    def test_examples(self):
        self.assertEqual(evaluate(0, 0, 0), Certificate(2, 1, None))
        self.assertEqual(evaluate(5, 12, 7), Certificate(72371911709841296642, 64**12, 3))
        self.assertEqual(evaluate(5, 12, 7).last(), 15)

    def test_invalid(self):
        for args in [(-1, 1, 1), (1, 0, 1), (0, 0, -1)]:
            with self.assertRaises(ValueError):
                evaluate(*args)
        with self.assertRaises(ValueError):
            counts(-1)
        with self.assertRaises(ValueError):
            survivors(3, -1)


if __name__ == "__main__":
    unittest.main()

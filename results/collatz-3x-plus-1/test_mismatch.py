import unittest
from fractions import Fraction
from itertools import takewhile

from verify_delay import Clock
from verify_joint import ternary
from verify_markers import records as consecutive
from verify_mismatch import (
    Jump, _enclose, _scaled, compare, records, scan, schedule, trace,
)


def step(x):
    return (3*x+1)//2 if x % 2 else x//2


def direct(x):
    origin = x
    odd = 0
    for t in range(3001):
        if x == 1:
            return Clock(t, odd)
        odd += x % 2
        x = step(x)
    raise AssertionError(f"independent test budget exhausted at {origin}")


def literal(x, plan):
    """Construct the auxiliary source, including its actual halving path."""
    p = plan.pairs[-1][0]
    ratio = lambda z: Fraction(z, 3**ternary(z))
    w = max(range(p), key=lambda i: ratio(x << i))
    z = x << w
    word = []
    odds = 0
    for j in range(p):
        h = ternary(z)
        word.append(1 + (z >= 2*3**h))
        odds += z % 2
        z = step(z)
        t = j + 1
        prediction = 2 + ternary(2**j) - ternary(2**t)
        if word[-1] == prediction:
            continue
        if (prediction, word[-1]) != (1, 2):
            raise AssertionError(word)
        ones = 0
        for k, digit in enumerate(reversed(word), start=1):
            ones += digit == 1
            if 2**k >= 3**(1+ones):
                return Jump(p, w, j-w, k, z, odds)
    raise AssertionError("no minimal suffix")


class MismatchTests(unittest.TestCase):
    def test_intervals(self):
        self.assertEqual(_scaled(1, 0, 0, 100000), 1)
        self.assertEqual(_scaled(0, 100000, 1, 0), -1)
        for d in (0, 1, 70, 2047, 2048, 4699, 12079):
            for bits in (8, 64, 128):
                lo, hi, s = _enclose(d, bits)
                self.assertLessEqual(lo << s, 3**d)
                self.assertGreaterEqual(hi << s, 3**d)
            for b in (1, 19):
                exact = b*3**d
                for offset in (-1, 0, 1):
                    if exact+offset > 0:
                        self.assertEqual(compare(exact+offset, 0, b, d), offset)
                for r in range(exact.bit_length()-1, exact.bit_length()+2):
                    self.assertEqual(compare(1, r, b, d), (2**r > exact) - (2**r < exact))

    def test_records(self):
        stop = 76000
        expected = [(1, 0)] + list(consecutive(stop))
        self.assertEqual(list(takewhile(lambda pair: pair[0] <= stop, records())), expected)
        for n in (1, 7, 27, 253, 997, 4096):
            pairs = schedule(n).pairs
            self.assertEqual(pairs, tuple(expected[:len(pairs)]))
            m = 3*(2*n+1)
            for i, (q, v) in enumerate(pairs[:-1]):
                self.assertEqual(m*2**q <= (m+1)*3**v, i == len(pairs)-2)
            (q, v), (p, u) = pairs[-2:]
            self.assertEqual(u*q, p*v+1)
            self.assertGreater(p, m)

    def test_permutation(self):
        for n in (1, 7, 27):
            plan = schedule(n)
            (q, _), (p, u) = plan.pairs[-2:]
            z = [Fraction(2**i, 3**ternary(2**i)) for i in range(p+1)]
            self.assertEqual(sorted(range(p), key=z.__getitem__), [j*q % p for j in range(p)])
            for t in range(1, p+1):
                self.assertEqual(ternary(2**t), t*u//p)
                self.assertEqual(plan.pick(t), next(i for i in range(1, t+1) if z[i] <= z[t]))
            self.assertEqual(plan.pick(p), p)

    def test_literal(self):
        plan = schedule(32)
        for x in range(1, plan.n+1):
            row = literal(x, plan)
            self.assertEqual(scan(x, row.j+1, plan), row)
            self.assertIsNone(scan(x, row.j, plan))
            self.assertGreater(row.j, x.bit_length()-1)
            w = row.w
            power = 3**(ternary(x)+ternary(2**w)+1)
            self.assertTrue((6*x << w) < 6*power < ((6*x+1) << w))
            if x % 2 == 0:
                self.assertEqual(plan.shift(x//2), w+1)

    def test_edge(self):
        # The selected suffix can have the full scheduled length.
        row = scan(2838, 40)
        self.assertEqual(row, Jump(75235, 75195, 39, 75235, 251, 23))
        self.assertEqual(row.w+row.j+1, row.k)
        self.assertIsNone(scan(2838, 39))
        self.assertEqual(scan(1, 2), Jump(27, 19, 1, 5, 1, 1))
        self.assertEqual(scan(7, 6), Jump(149, 59, 5, 65, 10, 4))
        self.assertEqual(scan(1455, 47), Jump(23673, 969, 46, 46, 251, 28))
        self.assertEqual(scan(1456, 47), Jump(23673, 17833, 46, 46, 244, 28))
        self.assertEqual(scan(27, 27), Jump(401, 84, 26, 46, 251, 19))
        self.assertEqual(scan(27, 27, schedule(4096)), Jump(75235, 50508, 26, 46, 251, 19))
        self.assertEqual(scan(993, 48), Jump(22619, 13486, 47, 401, 28, 27))
        self.assertEqual(scan(1723519, 333), Jump(17087915, 1705139, 332, 46, 244, 202))

    def test_range_changes_exit(self):
        self.assertEqual(scan(71, 49), Jump(1539, 1032, 48, 46, 244, 32))
        self.assertEqual(scan(71, 22, schedule(10000)), Jump(125743, 39946, 21, 15241, 251, 15))

    def test_traces(self):
        for x in list(range(1, 4097)) + [6171, 1723519, 2**71-1, 3**128+2]:
            rows, result = trace(x, 3000)
            self.assertEqual(result, direct(x))
            self.assertEqual(rows[-1].k, 5)
            self.assertTrue(all(r.k > 5 for r in rows[:-1]))
            self.assertEqual(rows[-1].y, 1)
            self.assertEqual((rows[0].k == 5), x & (x-1) == 0)
        for x, symbols in ((7, [65, 8, 5]), (27, [46, 317, 8, 5]), (993, [401, 65, 8, 5]),
                           (1455, [46, 317, 8, 5]), (1456, [46, 8, 5]), (1723519, [46, 8, 5])):
            self.assertEqual([r.k for r in trace(x, 1000).jumps], symbols)
        self.assertIsNone(trace(27, 71).result)
        self.assertEqual(trace(27, 72).result, Clock(70, 41))

    def test_huge_exponents(self):
        for s in (0, 1, 2, 20, 71, 200, 256):
            x = 1 << s
            self.assertIsNone(scan(x, s+1))
            row = scan(x, s+2)
            self.assertEqual((row.j, row.k, row.y), (s+1, 5, 1))
            self.assertEqual(trace(x, s+2).result, Clock(s, 0))
            self.assertEqual(row.w+s, schedule(x).shift(1))

    def test_domain(self):
        for args in ((0, 2), (1, -1)):
            with self.assertRaises(ValueError):
                trace(*args)
            with self.assertRaises(ValueError):
                scan(*args)
        with self.assertRaises(ValueError):
            scan(11, 8, schedule(10))
        with self.assertRaises(ValueError):
            schedule(0)
        for t in (0, 28):
            with self.assertRaises(ValueError):
                schedule(1).pick(t)
        with self.assertRaises(ValueError):
            compare(3, -1, 2, 3)
        self.assertIsNone(trace(1, 0).result)


if __name__ == "__main__":
    unittest.main()

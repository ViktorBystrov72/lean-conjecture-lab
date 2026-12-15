import unittest
from fractions import Fraction
from itertools import product

from verify_delay import Clock
from verify_trits import arrange, bounds, decode, observations, obstruction


def direct(x, limit):
    """Ordinary steps with the first visit at time zero allowed."""
    d = 0
    for time in range(limit + 1):
        if x == 1:
            return Clock(time - d, d)
        if x % 2:
            x = 3*x + 1
            d += 1
        else:
            x //= 2
    raise AssertionError("independent deadline exceeded")


def word(x, length):
    result = ""
    for _ in range(length):
        copy = x
        while copy >= 3:
            copy //= 3
        result += str(copy)
        x = (x + (x % 2)*(2*x+1)) // 2
    return result


class TritTests(unittest.TestCase):
    def test_digit_windows(self):
        rows = {}
        for x in range(1, 8193):
            w = word(x, 5)
            self.assertEqual(w, "".join(map(str, observations(x, 4))))
            self.assertNotIn("22", w)
            self.assertNotIn("111", w)
            self.assertEqual(w[0] == w[4] == "2", x in (2, 8))
            rows.setdefault(w, set()).add(x)
        self.assertEqual(len(rows), 7)
        self.assertEqual(rows["21212"], {2, 8})
        self.assertEqual({word(x, 5) for x in (16, 18, 24, 27, 32, 36)},
                         set(rows) - {"21212"})
        self.assertTrue(all(obstruction(w[:4]) is None for w in rows))

    def test_clocks(self):
        for x in list(range(1, 4097)) + [6171, 1723519, 2**71-1, 2**200, 3**80+1]:
            c = direct(x, 3000)
            self.assertEqual(decode(x, c.t+1), c)
            if x not in (1, 2, 4):
                self.assertIsNone(decode(x, c.t))
        self.assertEqual(decode(1, 0), Clock(0, 0))
        self.assertEqual(decode(2, 0), Clock(1, 0))
        self.assertEqual(decode(4, 0), Clock(2, 0))
        self.assertEqual(decode(27, 71), Clock(70, 41))
        self.assertEqual(decode(1723519, 350), Clock(349, 207))

    def test_intervals(self):
        for length in range(1, 8):
            b = length + 1
            groups = {}
            for x in range(3**b, 3**(b+1)):
                groups.setdefault(word(x, length), []).append(x)
            for digits in product("12", repeat=length):
                w = "".join(digits)
                lo, hi = bounds(w, b)
                self.assertEqual(groups.get(w, []), list(range(lo, hi)))
                self.assertEqual(obstruction(w) is None, lo < hi)
        self.assertEqual(bounds("12121", 5), (432, 486))

    def test_obstructions(self):
        for x, expected in ((2, 5), (8, 5), (27, 54), (993, 56), (1723519, 333)):
            w = word(x, expected+5)
            self.assertEqual(obstruction(w), expected)
            self.assertIsNone(obstruction(w[:expected-1]))
            if x in (27, 1723519):
                # The earliest obstructed prefix ends in a 46-digit witness.
                self.assertEqual(w[expected-5:expected], "11212")
                length = next(k for k in range(1, expected+1)
                              if 1 << k >= 3**(1+w[expected-k:expected].count("1")))
                self.assertEqual(length, 46)
        # Every realization of an obstructed word is below 2**(length-1).
        for x in range(1, 1000):
            n = x.bit_length()
            self.assertIsNone(obstruction(word(x, n)))
        self.assertIsNone(obstruction("".join(map(str, observations(2**12077, 12077)))))

    def test_arrangement(self):
        for args in [(16, 205, 3, 4, 3, 1), (2, 130, 1, 1, 1, 0),
                     (2, 123, 2, 2, 2, 0), (7, 200, 1, 2, 3, 0),
                     (16, 1200, 5, 3, 1, 0)]:
            z, time, width, number, mod, r = args
            answer = arrange(*args)
            self.assertIsNotNone(answer)
            c, cut, branches, starts = answer
            self.assertGreaterEqual(1 << branches, number)
            self.assertEqual(c.time, time)
            self.assertEqual(len(starts), number)
            xs = {x+i for x in starts for i in range(width)}
            self.assertEqual(len(xs), width*number)
            self.assertTrue(all(x % mod == r for x in starts))
            for x in xs:
                self.assertEqual(x // 3**cut, z)
                self.assertEqual(direct(x, time), c)
                self.assertEqual(word(x, z.bit_length()), word(z, z.bit_length()))
        c, cut, j, starts = arrange(16, 205, 3, 4, 3, 1)
        self.assertEqual((c, cut, j), (Clock(199, 6), 117, 2))
        self.assertEqual(starts[0], 1102152293730446005172813506406833060713703484433680641891)
        self.assertIsNone(arrange(16, 20))
        self.assertIsNone(arrange(1, 205, 3, max_odd=0))

    def test_horizons(self):
        self.assertLess(sum(Fraction(39, 41)**j for j in range(19)), Fraction(38, 3))
        self.assertEqual(11025*665-1054*6956, 1)
        self.assertLess(2**1054, 3**665)
        self.assertLessEqual(10**6*3**6956, 999415*2**11025)
        self.assertLess(2*11025//3 + 7, 12582912*Fraction(585, 10**6))
        # Integer enclosure of log_2 3 and the two much larger neighbours.
        a, b, base = 1, 3 << 96, 1 << 97
        for _ in range(96):
            b = b*b // base
            carry = b >= 2*base
            a = 2*a + carry
            b >>= carry
        self.assertEqual(a, 125573666586150569315490533898)
        p, u = 10439860591, 6586818670
        q, v = 103768467013, 65470613321
        self.assertEqual((p+q, p*v-q*u), (114208327604, 1))
        self.assertLess(q << 96, v*a)
        self.assertGreater(((p << 96) - u*(a+2))*Fraction(69, 100), Fraction(1 << 96, 10**11))

    def test_domain(self):
        for f, args in [(decode, (0, 2)), (decode, (2, -1)), (bounds, ("", 0)),
                        (bounds, ("12", 1)), (obstruction, ("120",)), (arrange, (0, 3)),
                        (arrange, (1, -3)), (arrange, (2, 10, 1, 0))]:
            with self.assertRaises(ValueError):
                f(*args)


if __name__ == "__main__":
    unittest.main()

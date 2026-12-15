import unittest
from collections import Counter
from fractions import Fraction
from itertools import product

from verify_palindromes import Forecast, forecast, minima, realizations, records, signature


def step(x):
    return x // 2 if x % 2 == 0 else 3*(x//2)+2


def digits(x, q):
    word = []
    for _ in range(q):
        h = x
        while h >= 3:
            h //= 3
        word.append(str(h))
        x = step(x)
    return "".join(word)


def ordinary(x):
    for t in range(3001):
        if x == 1:
            return t
        x = 3*x+1 if x % 2 else x//2
    raise AssertionError("independent test budget exhausted")


def minimal(w):
    """Check every subword using the uncompensated power inequality."""
    for i in range(len(w)):
        ones = 0
        for j in range(i, len(w)):
            ones += w[j] == "1"
            high = 2**(j+1-i) >= 3**(1+ones)
            if high != (i == 0 and j == len(w)-1):
                return False
    return True


class PalindromeTests(unittest.TestCase):
    def test_records(self):
        best = Fraction(3)
        low = []
        for j in range(1, 500):
            ratio = Fraction(2**j)
            while ratio >= 3:
                ratio /= 3
            if ratio < best:
                best = ratio
                low.append(j)
        self.assertEqual(list(records(499)), low)
        self.assertEqual(list(records(64)), [1, 2, 5, 8, 27, 46])
        for q in low[1:]:
            w = signature(q)
            self.assertEqual(w, w[::-1])
            self.assertTrue(minimal(w))

    def test_short_words(self):
        for q in range(1, 12):
            found = ["".join(w) for w in product("12", repeat=q) if minimal(w)]
            self.assertEqual(found, [signature(q)] if q in (2, 5, 8) else [])
        # The formal two-letter pattern is absent on positive orbits.
        for q in (2, 5, 8):
            direct = {x for x in range(1, 2**(q-1)) if digits(x, q) == signature(q)}
            self.assertEqual({x for x, _, _, _ in realizations(q)}, direct)
        self.assertEqual({x for x, *_ in realizations(5)}, {2, 8})
        self.assertEqual({x for x, *_ in realizations(8)}, {24, 26, 80})

    def test_windows(self):
        for q in (2, 5, 8, 27, 46, 65, 149):
            candidates = list(minima(q))
            self.assertEqual(len(candidates), len(set(candidates)))
            self.assertLessEqual(len(candidates), q*q*(16*q**16).bit_length())
            self.assertTrue(all(0 <= i < q and m > 0 for i, m in candidates))
        self.assertIn((19, 27), set(minima(46)))

    def test_position_table(self):
        # Counted by minimizing position. Directly replay every reported path.
        for q, expected in (
            (27, {(21, 7, 10): 60}),
            (46, {(3, 91, 244): 2, (19, 27, 251): 1, (22, 31, 251): 372,
                  (23, 47, 251): 107, (40, 7, 10): 27453, (41, 11, 10): 2}),
        ):
            rows = Counter()
            seen = set()
            for x, i, m, y in realizations(q):
                self.assertNotIn(x, seen)
                seen.add(x)
                v = x
                inputs = []
                for _ in range(q):
                    inputs.append(v)
                    v = step(v)
                self.assertEqual((v, inputs[i], min(inputs)), (y, m, m))
                self.assertEqual(digits(x, q), signature(q))
                rows[i, m, y] += 1
            self.assertEqual(rows, expected)

    def test_alignment(self):
        self.assertEqual(digits(1455, 62), digits(1456, 62))
        self.assertNotEqual(digits(1455, 63), digits(1456, 63))
        for x, t, last, s, q in ((27, 111, 69, 8, 46), (993, 93, 55, 29, 27),
                                 (1455, 140, 62, 1, 46), (1456, 96, 62, 1, 46),
                                 (1723519, 556, 348, 287, 46), (2169, 76, 50, 0, 46)):
            self.assertIsNone(forecast(x, last-1))
            self.assertEqual(forecast(x, last), Forecast(t, last, s, q))
            self.assertEqual(ordinary(x), t)

    def test_times(self):
        for x in list(range(1, 4097)) + [6171, 2**71-1, 3**80+1, 2**200]:
            self.assertEqual(forecast(x, 2500).time, ordinary(x))
        self.assertEqual(forecast(1, 0), Forecast(0, -1, 0, 0))
        self.assertEqual(forecast(2, 0).time, 1)
        self.assertEqual(forecast(4, 0).time, 2)
        self.assertEqual(forecast(8, 4).time, 3)

    def test_domain(self):
        for args in [(0, 3), (3, -1)]:
            with self.assertRaises(ValueError):
                forecast(*args)
        for length in [-1, 0, 1, 3, 10]:
            with self.assertRaises(ValueError):
                signature(length)
        with self.assertRaises(ValueError):
            list(records(-1))


if __name__ == "__main__":
    unittest.main()

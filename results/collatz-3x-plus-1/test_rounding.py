import unittest
from fractions import Fraction
from pathlib import Path

from verify_delay import Clock
from verify_joint import fee
from verify_residue import prefix
from verify_rounding import (Q, SCALE, SIZE, Outcome, abscissa, cap, certificate,
                             decode, extension, from_visit, index, paid, readings,
                             shadow, table)


def ordinary(x, limit):
    for i in range(limit + 1):
        if x == 1:
            return i
        x = 3*x+1 if x % 2 else x//2
    raise AssertionError("increase the independent deadline")


class RoundingTests(unittest.TestCase):
    def test_cells(self):
        cells = certificate()
        self.assertEqual((len(cells), cells[0]), (1728, 2909138))
        source = (Path(__file__).resolve().parents[2] / "ConjectureLab"
                  / "CollatzRoundGridTable.lean")
        self.assertIn(table(), source.read_text())
        # Compute the lookup by the octave rule, independently of bisect.
        for i, c in enumerate(cells):
            x = abscissa(i)
            b = max(2*Q, (2*x-Q)//3)
            k = i//Q
            j = max(0, k-1) if b < (Q << (k+1)) else k
            child = j*Q + (b >> (j+1)) - Q
            self.assertLessEqual(0, child)
            self.assertLess(child, SIZE)
            self.assertLessEqual(3 * abscissa(child), max(6*Q, 2*x-Q))
            self.assertEqual(abscissa(i+Q), 2*x)
            top = (cells[i+Q] if i+Q < SIZE
                   else 27*Q*SCALE//(4*(x+Q)) + 1)
            self.assertLessEqual(3*Q*(top + cells[child]) + SCALE*max(0, 7*Q-2*x),
                                 6*Q*c)

    def test_prefixes(self):
        value = Fraction()
        for k in range(10):
            self.assertEqual(Fraction(paid(k), 6**k), value)
            n = 2**(k+1)
            value += sum(fee(i, k) for i in range(n)) / n
        self.assertEqual(cap(), Fraction(31121341, 10**8))
        self.assertLess(cap(), Fraction(31122, 100000))

    def test_extra_interval(self):
        self.assertEqual(extension(), (257, 2788863))
        self.assertIsNone(shadow(2788863, 256))
        self.assertEqual(shadow(2788863, 257), 257)
        self.assertEqual(shadow(2, 1), 1)
        self.assertTrue(6**35 * (3*2**20-3) < 7**35 * 16382)
        self.assertEqual(257*35 + 174, 9169)

    def test_forced_reduction(self):
        for x in [3, 5, 7, 27, 993, 1723519, 2788863, 3145727]:
            k = shadow(x, 257)
            self.assertIsNotNone(k)
            self.assertTrue(any(7*prefix(x, i)[0] <= 6*x+2 for i in range(1, k+1)))

    def test_integer_positions(self):
        for j in (0, 4, 50, 1010):
            y = 3**j
            self.assertEqual(index(1, 0, y), 2*j)
            self.assertEqual(index(1, 0, 2*y), 2*j+1)
            if j:
                self.assertEqual(index(1, 0, y-1), 2*j-1)
        for x in (1, 2, 3, 27, 993, 1723519, 2**71-1):
            for t, r in enumerate(readings(x, 1000)):
                y, u = prefix(x, t)
                self.assertEqual(r, 2*u)
                self.assertTrue((x*3**u)**2 <= (y << t)**2 < 3*(x*3**u)**2)
                if y == 1:
                    break
            else:
                self.fail("no first visit in test range")

    def test_depth(self):
        for x in list(range(1, 301)) + [993, 6171, 1723519, 1394431, 2**71-1]:
            s, c = decode(x, 1000)
            self.assertIsInstance(c, Clock)
            self.assertIn(s-c.t, (1, 3))
            self.assertEqual(c.time, ordinary(x, 2000))
            self.assertEqual(c.time, (x*6**c.d-1).bit_length())
            self.assertEqual(prefix(x, s)[0], 2)
            for k in (0, 1, 5, 87):
                self.assertEqual(from_visit(x, c.t + 2*k), c)

    def test_budget(self):
        self.assertEqual(decode(1, 0), Outcome(None, None))
        self.assertEqual(decode(27, 72), Outcome(None, None))
        self.assertEqual(decode(27, 73), Outcome(73, None))
        self.assertEqual(decode(27, 76), Outcome(73, None))
        self.assertEqual(decode(27, 77), Outcome(73, Clock(70, 41)))
        self.assertEqual(decode(1723519, 356), Outcome(352, Clock(349, 207)))

    def test_domain(self):
        for f, args in [(decode, (0, 7)), (decode, (1, -1)), (shadow, (1, -1)),
                        (from_visit, (27, 69)), (from_visit, (27, 71)),
                        (index, (1, 1, 0)), (index, (3, 0, 1)),
                        (paid, (2, 1)), (paid, (-1,)), (paid, (1, 2, 0))]:
            with self.assertRaises(ValueError):
                f(*args)


if __name__ == "__main__":
    unittest.main()

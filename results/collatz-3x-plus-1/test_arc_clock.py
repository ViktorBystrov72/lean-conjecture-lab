"""Independent small checks of the operator, enclosure and time extraction."""

from fractions import Fraction
import unittest

from verify_arc_clock import Enclosure, enclose, polynomial


def ordinary(x: int) -> tuple[int, int]:
    cost = cuts = 0
    while x != 1:
        if x % 2:
            x = 3*x+1
        else:
            x //= 2
            cuts += 1
        cost += 1
        if cost > 10_000:
            raise AssertionError("reference horizon exceeded")
    return cuts, cost


class ArcTests(unittest.TestCase):
    def test_complete_polynomials(self):
        for depth in range(11):
            data = list(polynomial(depth))
            self.assertEqual(len(data), len(dict(data)))
            expected = {x: cost for x in range(1, (1 << depth)+1)
                        for t, cost in [ordinary(x)] if t <= depth}
            self.assertEqual(dict(data), expected)

    def test_enclosures(self):
        for x in [*range(1, 48), 159, 2**40]:
            cost = ordinary(x)[1]
            true = Fraction(x, 1 << cost)
            for k, depth in [(0, 0), (3, 4), (7, 14), (8, 19)]:
                box = enclose(x, k, depth)
                self.assertLessEqual(box.lower, true)
                self.assertLessEqual(true, box.upper)
                if box.time(x) is not None:
                    self.assertEqual(box.time(x), cost)
        self.assertEqual(enclose(3, 12, 25).time(3), 7)
        self.assertEqual(enclose(5, 10, 21).time(5), 5)
        self.assertEqual(enclose(1, 6, 8).time(1), 0)
        self.assertIsNone(enclose(27, 3, 6).time(27))

    def test_interval_endpoints(self):
        for x in [1, 7, 2**40]:
            value = Fraction(x, 1 << 80)
            self.assertEqual(Enclosure(value, value, 1).time(x), 80)
            self.assertIsNone(Enclosure(value, 2*value, 1).time(x))
            self.assertIsNone(Enclosure(Fraction(0), value, 1).time(x))
            with self.assertRaises(ArithmeticError):
                Enclosure(5*value/4, 7*value/4, 1).time(x)

    def test_input(self):
        for args in [(0, 0, 0), (1, -1, 0), (1, 0, -1)]:
            with self.assertRaises(ValueError):
                enclose(*args)
        with self.assertRaises(ValueError):
            enclose(1, 0, 0, bits=0)
        with self.assertRaises(ValueError):
            list(polynomial(-1))
        with self.assertRaises(ValueError):
            Enclosure(Fraction(2), Fraction(1), 0).time(1)


if __name__ == "__main__":
    unittest.main()

"""Regression checks for the integer return search."""

import unittest

from verify_markers import Return, arrives, minima, records, returns


class MarkerTests(unittest.TestCase):
    def test_records(self) -> None:
        self.assertEqual(list(records(46)), [(2, 1), (5, 3), (8, 5), (27, 17), (46, 29)])
        for p, u in records(100):
            self.assertLess(3**u, 2**p)
            for q in range(1, p):
                for v in range(q):
                    if 3**v < 2**q:
                        self.assertLess(2**p * 3**v, 2**q * 3**u)

    def test_integer_band(self) -> None:
        for p in range(2, 40):
            for u in range(p):
                two = 2**p
                gap = two - 3**u
                if gap <= 0:
                    with self.assertRaises(ValueError):
                        minima(p, u)
                    continue
                self.assertEqual(list(minima(p, u)), [
                    m for m in range(1, u * two // (3 * gap) + 1, 2)
                    if two <= 2 * gap * (m + 1) and (3 * m + 1) * gap < u * two
                ])

    def test_first_visit(self) -> None:
        self.assertTrue(arrives(47, 47, 0, 0))
        self.assertTrue(arrives(3, 1, 5, 2))
        self.assertFalse(arrives(3, 1, 7, 3))
        self.assertFalse(arrives(3, 1, 5, 3))

    def test_first_returns(self) -> None:
        for p, u in records(46):
            expected = [Return(47, 24, 377, 3, 47)] if p == 27 else []
            self.assertEqual(list(returns(p, u)), expected)


if __name__ == "__main__":
    unittest.main()

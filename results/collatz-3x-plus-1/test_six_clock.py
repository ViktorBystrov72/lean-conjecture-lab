"""Compare the six-start formula with literal trajectories."""

import unittest

from verify_six_clock import Meeting, date, meeting


def next_label(label: tuple[int, int]) -> tuple[int, int]:
    d, y = label
    if y % 2:
        return d+1, (3*y+1)//2
    return d, y//2


class SixTests(unittest.TestCase):
    def check_six(self, x):
        m = meeting(x)
        self.assertEqual(date(x), m.shortcuts)
        self.assertTrue(x <= m.left < m.right <= x+5)
        self.assertLessEqual(m.right-m.left, 2)
        self.assertGreater(m.value, 2)
        self.assertLessEqual(m.shortcuts, 1+(x+3).bit_length())
        labels = [(0, x+i) for i in range(6)]
        i, j = m.left-x, m.right-x
        for _ in range(m.shortcuts):
            self.assertEqual(len(set(labels)), 6)
            self.assertGreater(min(labels[i][1], labels[j][1]), 1)
            labels = [next_label(label) for label in labels]
        self.assertEqual(len(set(labels)), 5)
        self.assertEqual(labels[i], labels[j])
        self.assertEqual(labels[i], (m.odd, m.value))
        for start in (m.left, m.right):
            y = start
            for _ in range(m.ordinary):
                self.assertGreater(y, 1)
                y = 3*y+1 if y % 2 else y//2
            self.assertEqual(y, m.value)

    def test_intervals(self):
        for x in range(8, 4104):
            self.check_six(x)

    def test_sparse_exceptions(self):
        for n in [*range(4, 25), 49, 126, 127, 1000]:
            for c in (1, 3, 5, 31, 2**91+7):
                x = (c << n) - 3
                self.check_six(x)
                self.assertEqual(date(x), n+2)
                self.assertLessEqual(date(x+1), 4)

    def test_short(self):
        self.assertEqual(meeting(8), Meeting(12, 13, 3, 1, 5))
        self.assertEqual(meeting(23), Meeting(24, 26, 4, 1, 5))
        self.check_six(11964567888947214024703)

    def test_waiting(self):
        for t in range(5, 13):
            self.assertEqual([x for x in range(8, 5000) if date(x) > t],
                             list(range(2**(t-1)-3, 5000, 2**(t-1))))
        self.assertEqual(date((1 << 1_000_000)-3), 1_000_002)

    def test_threshold(self):
        for x in (-1, 0, 1, 7):
            with self.assertRaises(ValueError):
                meeting(x)


if __name__ == "__main__":
    unittest.main()

import unittest
from itertools import islice
from math import comb

from verify_binary import clock, readings
from verify_delay import Clock
from verify_sync import Label, Sample, interval, labels, sample, spans


def direct(t, x, k=0):
    for _ in range(t):
        if x % 2:
            k += 1
            x = 3*x + 1
        x //= 2
    return Label(k, x)


def run(t, x, width):
    state = direct(t, x)
    return all(direct(t, x+i) == state for i in range(1, width))


def ordinary(x):
    for t in range(1000):
        if x == 1:
            return t
        x = 3*x+1 if x % 2 else x//2
    raise AssertionError("example exceeded the ordinary step budget")


class SyncTests(unittest.TestCase):
    def test_levels(self):
        for t in range(11):
            period = 1 << t
            row = labels(t)
            self.assertEqual(len(row), period)
            for r, (k, y) in enumerate(row):
                self.assertEqual(direct(t, r), (k, y))
                self.assertEqual(direct(t, r+17*period), (k, y+17*3**k))
            self.assertEqual(sum(2**v.odd for v in row), 3**t)
            for j in range(t+1):
                self.assertEqual(sum(v.odd == j for v in row), comb(t, j))
            self.assertFalse(run(t, period-1, 2))

    def test_segments(self):
        for t in range(9):
            row = labels(t)
            for lo, hi in spans(row):
                self.assertEqual(row[lo:hi], [row[lo]]*(hi-lo))
                if lo:
                    self.assertNotEqual(row[lo-1], row[lo])
                if hi < len(row):
                    self.assertNotEqual(row[hi], row[lo])
            for width in (1, 2, 3, 5, 8, 1 << 80):
                for b in range(t+1):
                    for r in range(1 << b):
                        starts = range(r, 1 << t, 1 << b)
                        good = [x for x in starts if run(t, x, width)]
                        self.assertEqual(sample(row, width, b, r),
                                         Sample(len(starts)-len(good), len(starts),
                                                good[0] if good else None))

    def test_tails(self):
        for width in (2, 3, 4, 7, 8, 11, 32):
            k = width.bit_length()-1
            last = 1
            for t in range(13):
                row = labels(t)
                f, size, _ = sample(row, width)
                self.assertLessEqual(f, 2*last)
                last = f
                self.assertLessEqual((k*size)**2, (k*k+3*max(0, t-k))*f*f)
                if t >= k:
                    for r in range(1 << k):
                        f, size, _ = sample(row, width, k, r)
                        self.assertLessEqual((k*size)**2, (k*k+3*(t-k))*f*f)

    def test_boundary(self):
        for t in range(1, 11):
            row = labels(t)
            for b in range(1, t+1):
                f, size, _ = sample(row, 2, b, (1 << b)-1)
                self.assertLessEqual((b*size)**2, (b*b+3*(t-b))*f*f)
                if t < 2*b:
                    self.assertEqual(f, size)

    def test_grid(self):
        for t in range(9):
            for x in range(90):
                v = direct(t, x) == direct(t, 3*x+2, 1)
                self.assertEqual(v, run(t+1, 2*x, 2))
                for k in range(t+1):
                    base = (3**k*x) >> t
                    nxt = (3**(k+1)*x) >> t
                    self.assertIn(nxt-3*base, range(3))

    def test_intervals(self):
        for t in range(8):
            row = labels(t)
            bound = 9 << t
            for start in (0, 1, bound-3, bound, bound+19):
                for width in (1, 2, 3, 7):
                    for size in (1, 8, 49, 271):
                        good = [x for x in range(start, start+size) if run(t, x, width)]
                        low, high = interval(row, width, start, size)
                        self.assertEqual(low, size-len(good))
                        self.assertEqual(high, size-sum(x >= bound for x in good))
                        self.assertLessEqual(high-low, bound)

    def test_table(self):
        row = labels(16)
        for w, f, x in ((2, 40295, 2), (4, 62405, 98), (8, 65509, 1680),
                        (16, 65536, None)):
            self.assertEqual(sample(row, w), (f, 65536, x))
        for w, f, x in ((2, 8012, 631), (4, 8153, 943), (8, 8192, None),
                        (16, 8192, None)):
            self.assertEqual(sample(row, w, 3, 7), (f, 8192, x))
        self.assertEqual(interval(row, 8, 1, 2**32), (4293197824, 4293198067))

    def test_readings(self):
        x = (9 << 16)+1680
        signal = list(islice(readings(x), 180))
        self.assertEqual(signal[:8], [20, 21, 23, 24, 26, 27, 29, 31])
        for y in range(x, x+8):
            self.assertEqual(direct(16, y), (6, 6580))
            self.assertEqual(signal, list(islice(readings(y), len(signal))))
            self.assertEqual(clock(y, 54), Clock(105, 54))
            self.assertEqual(ordinary(y), 159)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            labels(-1)
        row = labels(3)
        for args in ((0, 0, 0), (1, 4, 0), (2, -1, 0), (2, 1, 2), (1, 1, -1)):
            with self.assertRaises(ValueError):
                sample(row, *args)
        for args in ((1, 0, 0), (2, -1, 1), (0, 0, 1)):
            with self.assertRaises(ValueError):
                interval(row, *args)


if __name__ == "__main__":
    unittest.main()

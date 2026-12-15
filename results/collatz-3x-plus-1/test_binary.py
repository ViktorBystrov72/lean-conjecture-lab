import unittest
from itertools import islice

from verify_binary import bound, clock, decode, jump, offset, readings, seed
from verify_delay import Clock
from verify_joint import ternary
from verify_mismatch import scan, schedule
from verify_pairs import pair


def direct(x):
    y = x
    odd = 0
    for ordinary in range(3000):
        if y == 1:
            return Clock(ordinary-odd, odd)
        odd += y % 2
        y = 3*y+1 if y % 2 else y//2
    raise AssertionError(f"ordinary budget exhausted at {x}")


def sample(x, size):
    return list(islice(readings(x), size))


def positions(x, size):
    ones = []
    v = x
    for t in range(2*size):
        if v < 2*3**ternary(v):
            ones.append(t)
        v = (3*v+1)//2 if v % 2 else v//2
    return ones[:size]


class BinaryTests(unittest.TestCase):
    def test_ones(self):
        for x in list(range(1, 257)) + [993, 6171, 1723519, 3**91+2]:
            h = ternary(x)
            actual = positions(x, h+24)
            self.assertEqual(actual[:h+1],
                             [(x//3**(h-i)).bit_length()-1 for i in range(h+1)])
            self.assertEqual(actual[h:], [j-4 for j in sample(x, 26)[2:]])
            u = ternary(16*x)-2
            self.assertEqual(positions(16*x, u+26)[u:], sample(x, 26))

    def test_persistence(self):
        for x in range(1, 2049):
            c = direct(x)
            data = sample(x, c.d+12)
            self.assertEqual(decode(data), c)
            self.assertEqual(c.t, data[c.d])
            self.assertIsNone(decode(data[:c.d+3]))
            for i, (v, w) in enumerate(zip(data, data[3:])):
                self.assertEqual(w-v == 6, i >= c.d)
                self.assertIn(data[i+1]-v, (1, 2))
            self.assertEqual(data[c.d+3], c.t+6)

    def test_edge(self):
        self.assertIsNone(decode([]))
        self.assertIsNone(decode([0, 2, 4]))
        for t in (0, 1, 2, 13, 71, 1024):
            self.assertEqual(clock(1 << t, 0), Clock(t, 0))
            self.assertIsNone(clock(5 << t, 0))
            self.assertEqual(clock(5 << t, 1), Clock(t+4, 1))
        self.assertIsNone(clock(27, 40))
        self.assertEqual(clock(27, 41), Clock(70, 41))
        for x in (993, 1455, 1456, 1723519, 2**71-1, 3**128+2):
            c = direct(x)
            self.assertEqual(clock(x, c.d), c)

    def test_shared_grid(self):
        for x in range(1, 129):
            v, odds, images = x, 0, [x]
            for t in range(48):
                for j, image in enumerate(images):
                    self.assertEqual(image >> t, v//3**(odds-j))
                if v % 2:
                    odds += 1
                    images.append((3*v+1) << t)
                v = (3*v+1)//2 if v % 2 else v//2

    def test_mismatch(self):
        for x in list(range(1, 513)) + [993, 1455, 1456, 2838, 1723519, 2**71, 3**61+1]:
            for plan in (None, schedule(max(10000, x))):
                row = scan(x, 2000, plan)
                self.assertIsNotNone(row)
                self.assertEqual(jump(x, row.j+1, plan), row)
                self.assertIsNone(jump(x, row.j, plan))
        self.assertEqual(jump(71, 49).y, 244)
        self.assertEqual(jump(71, 22, schedule(10000)).y, 251)

    def test_exact_window(self):
        x = seed(3, 27)
        self.assertEqual(x, 39768215)
        self.assertEqual(bound(3, 0, 5), 1067256000)
        self.assertEqual(sample(x, 7), [26, 27, 29, 30, 32, 34, 36])
        self.assertEqual(direct(x), Clock(30, 3))
        for i, z in enumerate((256, 64, 256, 112, 192), 1):
            self.assertEqual(sample(x+i, 7), [26, 27, 29, 30, 32, 34, 35])
            self.assertEqual(offset(3, i), z)
            self.assertEqual(direct(x+i), Clock(119, 59))

    def test_family(self):
        for d in range(6):
            m, n = 9, 4
            limit = bound(d, n, m)
            b = 3**d
            while b < 2 or 1 << (d+b) <= limit:
                b += 2*3**d
            for a in (b, b+2*3**d):
                x = seed(d, a)
                t = d+a
                row = sample(x, d+4)
                self.assertEqual(decode(row), Clock(t, d))
                for i in range(1, m+1):
                    v = x+i
                    for _ in range(d):
                        v = 3*v + (v & -v)
                    z = offset(d, i)
                    self.assertEqual(v, (1 << t)+z)
                    data = sample(x+i, d+4)
                    self.assertEqual(data[:-1], row[:-1])
                    self.assertEqual(data[-1]+1, row[-1])
                    self.assertIsNone(clock(x+i, d+n))
                    c = clock(x+i, 1000)
                    if c is not None:
                        self.assertGreater(c.t, t+n)
                        self.assertGreater(4*c.time+5*z.bit_length(), 4*(t+d)+5*t)

    def test_pairs(self):
        for x in list(range(1, 513)) + [1723519, 2**71]:
            y = pair(x)
            c = direct(x)
            data = sample(y, c.d+10)
            self.assertEqual(data, sample(y+1, len(data)))
            self.assertEqual(data[5:], [v+11 for v in sample(x, len(data)-2)[3:]])
            self.assertEqual(decode(data), Clock(c.t+11, c.d+2))

    def test_invalid(self):
        for args in ((0, 3), (1, -1)):
            with self.assertRaises(ValueError):
                clock(*args)
            with self.assertRaises(ValueError):
                jump(*args)
        with self.assertRaises(ValueError):
            jump(11, 5, schedule(10))
        for d, b in ((0, 1), (2, 10), (-1, 10)):
            with self.assertRaises(ValueError):
                seed(d, b)
        with self.assertRaises(ValueError):
            offset(1, 0)
        with self.assertRaises(ValueError):
            bound(1, -1, 0)


if __name__ == "__main__":
    unittest.main()

"""Check the shrinking-window readout against actual real samples and orbits."""

import cmath
from fractions import Fraction
import unittest

from verify_microscopic_clock import grid, kernel, polynomial, read


def direct(n, budget):
    t = d = 0
    while n != 1 and d <= budget:
        d += n % 2
        n = (3*n+1)//2 if n % 2 else n//2
        t += 1
    return (d, t) if d <= budget else (None, None)


def raw_samples(x, g, center, phase):
    # Circular convolution of the actual second differences with all boxes.
    size = g.size
    root = cmath.exp(2j*cmath.pi/size)
    terms = list(polynomial(g))
    samples = [
        2*sum(3**d*2.0**(1-16**d-t)*root**((n*(center+j)+phase) % size)
              for n, t, d in terms).real
        for j in range(size)
    ]
    target = x << g.k
    a = [(2*v-samples[j-1]-samples[(j+1) % size])*root**((-target*j) % size)
         for j, v in enumerate(samples)]
    for _ in range(g.repeats):
        for sign in (1, -1):
            a = [sum(a[(j+sign*i) % size] for i in range(g.box))/g.box
                 for j in range(size)]
    return target*abs(a[0])/abs(1-root**target)**2


class MicroscopicClockTest(unittest.TestCase):
    def test_common_grid(self):
        g = grid(32, 2, 8)
        for n in range(1, g.limit+1):
            r = read(n, g, center=731, phase=-81)
            self.assertEqual((r.odd, r.shortcuts), direct(n, g.budget))
            self.assertLessEqual(r.upper-r.lower, 1 << (r.bits-g.m-5))

    def test_exact_enclosures(self):
        g = grid(27, 2, 24)
        for n in (1, 3, 5, 12, 27):
            r = read(n, g, center=1234567, phase=3875)
            d, t = direct(n, g.budget)
            self.assertEqual((r.odd, r.shortcuts), (d, t))
            value = 0 if d is None else Fraction(n*3**d, 1 << (t+16**d-1))
            slack = Fraction(1, 1 << (g.m+4))
            self.assertGreaterEqual(Fraction(r.lower, 1 << r.bits), value-slack)
            self.assertLessEqual(Fraction(r.upper, 1 << r.bits), value+slack)

    def test_actual_real_samples(self):
        for g, x in ((grid(2, 0, 4), 2), (grid(1, 1, 4), 1)):
            center, phase = 13, 81
            s = raw_samples(x, g, center, phase)
            r = read(x, g, center=center, phase=phase)
            self.assertAlmostEqual(s, r.lower/(1 << r.bits), places=10)

    def test_limits_and_kernel(self):
        with self.assertRaises(ValueError):
            grid(2, -1, 3)
        with self.assertRaises(ValueError):
            grid(0, 2, 3)
        with self.assertRaises(ValueError):
            grid(1, 1, 2)
        g = grid(16, 0, 6)
        with self.assertRaises(ValueError):
            read(17, g)
        self.assertEqual(read(1, g).ordinary, 0)
        self.assertEqual(read(16, g).ordinary, 4)
        self.assertIsNone(read(5, g).ordinary)
        unit = 1 << 80
        self.assertEqual(kernel(-g.size, g, unit), (unit, unit))
        self.assertEqual(kernel(g.size//g.box, g, unit), (0, 0))


if __name__ == "__main__":
    unittest.main()

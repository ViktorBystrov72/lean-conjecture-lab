"""Independent small checks of the integer computations in tilted-energy.md."""

from fractions import Fraction as F
from itertools import product
import unittest

from verify_tilted_energy import counts, cyclic_energy, log2_bounds, price, root_upper


class TiltedEnergyTest(unittest.TestCase):
    def test_binary_numerators(self):
        for b in range(8):
            size = 1 << b
            seen = {}
            for bits in product((0, 1), repeat=b):
                k = z = 0
                for i, d in enumerate(bits):
                    if d:
                        z += (1 << i)*pow(3, -k, size)
                        k += 1
                self.assertNotIn(z % size, seen)
                seen[z % size] = k
            self.assertEqual(list(counts(b)), [seen[i] for i in range(size)])

    def test_integer_product(self):
        for a in ([0], [3], [1, 5, 20], [0, 2, 1, 4], [10**25, 0, 1, 3, 10**18]):
            n = len(a)
            expected = sum(sum(a[i]*a[(j-i) % n] for i in range(n))**2 for j in range(n))
            self.assertEqual(cyclic_energy(a), expected)
        with self.assertRaises(ValueError):
            cyclic_energy([-1])

    def test_logarithms(self):
        for j in range(-9, 10):
            self.assertEqual(log2_bounds(F(2)**j), (j, j))
        a, b = log2_bounds(F(3))
        self.assertTrue(F("1.58496250072115") < a <= b < F("1.58496250072116"))
        for tau in (F(1, 4), F(15, 64)):
            v = root_upper(tau)
            self.assertTrue((v-F(1, 10**12))**tau.denominator
                            < 3**tau.numerator <= v**tau.denominator)

    def test_pair_formula(self):
        w = F(3, 2)
        row = price(w, 2)
        exact = ((1+w)**8+(1-w)**4*(1+w)**4+2*(1+w*w)**2*(1-w)**4)/4
        a, b = log2_bounds(exact)
        self.assertTrue(a/8 <= row.log_upper <= b/8+F(1, 10**11))


if __name__ == "__main__":
    unittest.main()

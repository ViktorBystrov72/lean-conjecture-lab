"""Independent checks of the leading-bit clock decoder."""

from decimal import Decimal, localcontext
from itertools import product
import unittest

from verify_delay import Clock
from verify_prefix_clocks import by_runs, floor_sum, log_index, predict, rotation, tails


def reference(x: int) -> tuple[Clock, int]:
    t = d = count = 0
    previous = False
    while x != 1:
        if t > 10000:
            raise AssertionError("reference deadline exhausted")
        odd = bool(x & 1)
        count += odd and not previous
        previous = odd
        if odd:
            x = 3*x + 1
            d += 1
        x >>= 1
        t += 1
    return Clock(t, d), count


class PrefixTests(unittest.TestCase):
    def test_floor_sum(self):
        for n, m, a, b in product(range(8), range(1, 10), range(-6, 9), range(-7, 7)):
            self.assertEqual(floor_sum(n, m, a, b),
                             sum((a*i+b)//m for i in range(n)))

    def test_rotation(self):
        for m in range(1, 13):
            for a, b, width in product(range(m+1), range(-m, m+1), range(1, m+1)):
                n = m+2
                hits = [i for i in range(1, n+1) if (a*i+b) % m < width]
                expected = hits[0] if len(hits) == 1 else (0 if hits else None)
                self.assertEqual(rotation(n, m, a, b, width), expected)

    def test_log_index(self):
        with localcontext() as ctx:
            ctx.prec = 180
            ln2 = Decimal(2).ln()
            for bits in [1, 5, 20, 41, 95, 280]:
                for x in [1, 2, 3, 17, 63, 65, 2**460-1, 3**127+1]:
                    expected = Decimal(x).ln() / ln2 * (1 << bits)
                    self.assertLess(abs(log_index(x, bits)-expected), 2)

    def test_tails(self):
        for bits in range(1, 10):
            for k in range(4):
                expected = {}
                for y in range(1, 1 << bits, 2):
                    c, runs = reference(y)
                    if runs <= k:
                        expected[y] = c
                actual = list(tails(bits, k))
                self.assertEqual(len(actual), len(expected))
                self.assertEqual(dict(actual), expected)

    def test_complete_check(self):
        for x in range(1, 4097):
            c, runs = reference(x)
            self.assertEqual(by_runs(x, runs), c)
            if runs:
                self.assertIsNone(by_runs(x, runs-1))

    def test_short_prefixes(self):
        for x in range(1, 1025):
            c, runs = reference(x)
            if runs > 3:
                continue
            n = x.bit_length()
            for p in range(1, n+1):
                for odd in [False, True] if x % 2 else [False]:
                    result = predict(n, x >> (n-p), runs, odd=odd)
                    if result is not None:
                        self.assertEqual(result.clock, c, (x, n, p, runs))
                        self.assertLessEqual(result.bits, p)
                    elif p == n:
                        self.fail(f"missing full answer for {x}")

    def test_one_run_no_input(self):
        # x=(2**e-1)/3, e even. The omitted low bits are never constructed.
        e = 1 << 160
        p = 512
        prefix = (1 << (p+1)) // 3
        result = predict(e-1, prefix, 1, odd=True)
        self.assertIsNotNone(result)
        self.assertEqual(result.clock, Clock(e, 1))
        self.assertLessEqual(result.bits, p)
        self.assertIsNone(predict(e-1, 0b101, 1, odd=True))

    def test_two_runs_no_input(self):
        # z=(2**e-1)/3 is 1 mod 3, x=(2**e*z-1)/3.
        e = 6*(1 << 50)+2
        p = 512
        prefix = (1 << (p+3)) // 9
        for shift in (0, 1, 2**38):
            n = 2*e-3+shift
            result = predict(n, prefix, 2, odd=not shift)
            self.assertIsNotNone(result)
            self.assertEqual(result.clock, Clock(2*e+shift, 2))
            self.assertLessEqual(result.bits, p)

    def test_even_short_odd_part(self):
        for y in [1, 3, 5, 7, 13, 21, 85]:
            c, k = reference(y)
            if k > 2:
                continue
            shift = 2**24
            n = y.bit_length()+shift
            prefix = y << (160-y.bit_length())
            result = predict(n, prefix, k)
            self.assertIsNotNone(result, y)
            self.assertEqual(result.clock, Clock(c.t+shift, c.d))

    def test_bad_arguments(self):
        for f, args in [(by_runs, (0, 1)), (by_runs, (1, -1)),
                        (predict, (3, 15, 1)), (predict, (3, 0, 1)),
                        (predict, (1, 1, -1)), (floor_sum, (1, 0, 1, 0)),
                        (log_index, (0, 10)), (rotation, (1, 2, 1, 0, 3))]:
            with self.assertRaises(ValueError):
                f(*args)


if __name__ == "__main__":
    unittest.main()

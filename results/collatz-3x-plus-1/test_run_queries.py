"""Tests for exact random-access decoders, including virtual very long inputs."""

from unittest import TestCase, main

from test_prefix_clocks import reference
from verify_delay import Clock
from verify_prefix_clocks import by_runs, tails
from verify_run_queries import (_approximation, _center_range, _low_bound,
                                _max_lift, _next_one, _probes, _small_template,
                                _ternary_length, _theta, one_run, two_runs)


def read_and_check(case, decoder, x, shift, clock):
    n = x.bit_length() + shift
    calls = []

    def bit(i):
        case.assertTrue(1 <= i <= n)
        calls.append(i)
        if i > x.bit_length():
            return 0
        return (x >> (x.bit_length()-i)) & 1

    result = decoder(n, bit)
    case.assertEqual(result.positions, tuple(calls))
    case.assertEqual(len(calls), len(set(calls)))
    case.assertEqual(result.clock, Clock(clock.t+shift, clock.d), (x, shift))
    return result.positions


class OneRunTests(TestCase):
    def test_small(self):
        for x in range(1, 1024):
            clock, runs = reference(x)
            if runs <= 1:
                read_and_check(self, one_run, x, 0, clock)

    def test_cutoffs(self):
        for a in range(1, 7):
            for i in (1, 3, 5, 13):
                b = i*3**(a-1)
                if b < 3:
                    continue
                x = ((((1 << b)+1)//3**a) << a)-1
                clock = Clock(a+b, a)
                self.assertEqual(by_runs(x, 1), clock)
                for shift in (0, 1, 42, 2**160):
                    positions = read_and_check(self, one_run, x, shift, clock)
                    g = _ternary_length(2*(x.bit_length()+shift))
                    self.assertLessEqual(len(positions), g.bit_length()+16)
                    self.assertLessEqual(max(positions), 4*g+20)

    def test_approximation(self):
        for g in list(range(1, 17))+[33, 101, 402, 1500]:
            q, c, d = _approximation(g)
            self.assertTrue(1 <= q <= 512*g)
            self.assertLess(256*g*c, d)
            self.assertIn(3**q, (d, d-c))
            w = d-c if d == 3**q else d
            self.assertEqual(w & (w-1), 0)

    def test_next_one(self):
        for a in range(1, 60):
            for p in [0, 1, 23, 87]:
                j = _next_one(a, p)
                self.assertGreater(j, p)
                self.assertLessEqual(j-p, (3**a).bit_length())
                self.assertEqual(_theta(a, j), (_theta(a, p) << (j-p))+1)

    def test_no_full_start(self):
        # x=(2**e-1)/3 with e even has the bits 101...01.
        e = 1 << 160
        result = one_run(e-1, lambda i: i % 2)
        self.assertEqual(result.clock, Clock(e, 1))
        self.assertLessEqual(len(result.positions), 24)
        self.assertLessEqual(max(result.positions), 256)
        power = one_run(e-1, lambda i: int(i == 1))
        self.assertEqual(power.clock, Clock(e-2, 0))

    def test_invalid(self):
        for n, b in [(0, 1), (1, 0), (8, 2)]:
            with self.assertRaises(ValueError):
                one_run(n, lambda _: b)


class TwoRunTests(TestCase):
    def test_lifts(self):
        for y in range(1, 80):
            best = 0
            for b in range(1, 85):
                m, a = (y << b)+1, 0
                while m % 3 == 0:
                    m //= 3
                    a += 1
                best = max(a, best)
                self.assertEqual(_max_lift(y, b), best, (y, b))
        self.assertEqual(_max_lift((3**400-1)//2, 2**50), 400)
        self.assertEqual(_max_lift(1, 3**300), 301)

    def test_centers(self):
        for d in [1, 2, 17, 100, 127, 1000, 5117]:
            z = 3**d
            for p in [1, 4, 50, 136, 501]:
                for offset in [-200, -1, 0, 1, 2, 700]:
                    shift = z.bit_length()+offset
                    lo, hi = _center_range(shift, d, p)
                    exact = min(1 << (p+1), (1 << max(0, p+shift)) // z)
                    self.assertTrue(lo <= exact <= hi)
                    self.assertLessEqual(hi-lo, 1)
        self.assertEqual(_center_range(0, 2**120, 13), (0, 0))
        self.assertEqual(_center_range(2**123, 2**120, 13), (16384, 16384))

    def test_templates(self):
        # Arbitrarily long initial shifts and a nontrivial small tail.
        for y, c in tails(8, 1):
            if y % 3 == 0:
                continue
            b = 100 + int(y % 3 == 1)
            x = ((y << (b+1))-1)//3
            big_shift = 1 << 120
            n = x.bit_length()+big_shift
            small = Clock(b+1+c.t+big_shift, 1+c.d)
            self.assertEqual(by_runs(x, 2), Clock(b+1+c.t, 1+c.d))
            prefix = x >> (x.bit_length()-28)
            template = _small_template(n, small, 8, prefix, 85)
            self.assertEqual(template, x >> (x.bit_length()-85))

    def test_probes(self):
        for a in range(32, 64):
            for b in range(32, 64):
                probes = _probes(a, b, 6)
                truncations = [(b >> i) << i for i in range(6)]
                if not probes:
                    self.assertIn(a, truncations)
                else:
                    self.assertLessEqual(len(probes), 2)
                    for z in truncations:
                        self.assertTrue(any(((a ^ z) >> (6-j)) & 1 for j in probes))

    def test_small(self):
        for x in range(1, 2049):
            clock, runs = reference(x)
            if runs <= 2:
                read_and_check(self, two_runs, x, 0, clock)

    def test_generated(self):
        for x, c in tails(40, 2):
            if (x % 11) not in (1, 4):
                continue
            for shift in (0, 12, 200):
                read_and_check(self, two_runs, x, shift, c)
                self.assertLessEqual(c.d, _low_bound(x.bit_length()+shift, 40))

    def test_no_full_start(self):
        # x=(2**(2e)-2**e-3)/9, its first e-4 digits are those of 8/9.
        e = 6*(1 << 50)+2

        def bit(i):
            self.assertLess(i, 512)
            return (1 << (i+3)) // 9 & 1

        for shift in (0, 1, 2**38):
            result = two_runs(2*e-3+shift, bit)
            self.assertEqual(result.clock, Clock(2*e+shift, 2))
            self.assertEqual(len(set(result.positions)), len(result.positions))
        for x in [1, 5, 13, 21, 85]:
            read_and_check(self, two_runs, x, 2**100, by_runs(x, 2))


if __name__ == "__main__":
    main()

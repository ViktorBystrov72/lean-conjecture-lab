"""Scalar comparisons for dyadic thresholds and peaks."""

from random import Random
from unittest import TestCase

from verify_carrier_levels import Grid, Level, profile
from verify_carrier_windows import CLIPPED, DOUBLED, ORIGINAL, Visit, schedule
from verify_delay import Clock


def scalar(x, base):
    e = 0
    while x < base:
        e -= 1
        x *= 2
    while x >= 2*base:
        e += 1
        base *= 2
    return Level(e, x == base)


class LevelTests(TestCase):
    def test_grid(self):
        for b in (1, 7, 8, 10, 17, 2**600, 2**605+1, 2**620-1):
            grid = Grid(b)
            for m in (1, 5, 15, 16, 77, 2**608+43):
                for shift in (-13, 0, 7, 611):
                    self.assertEqual(grid.read(m, shift), scalar(
                        m << max(shift, 0), b << max(-shift, 0)))

    def check_profile(self, x, through, base, rate=ORIGINAL):
        result = profile(x, through, base, rate)
        self.assertEqual(result.data, schedule(x, through, rate))
        states = []
        ordinary = [(0, x)]
        d = 0
        for i in range(through+1):
            clock = Clock(i, d)
            states.append(Visit(clock, x))
            ordinary.append((clock.time, x))
            self.assertEqual(result.levels[i], scalar(x, base))
            if i < through:
                if x%2:
                    d += 1
                    x = 3*x+1
                    ordinary.append((clock.time+1, x))
                x //= 2
        selected = [states[c.t] for c in result.data.dates]
        self.assertEqual(result.peak, max(states, key=lambda v: v.value))
        self.assertEqual(result.ordinary_peak, max(ordinary, key=lambda v: v[1]))
        self.assertEqual(result.carrier_peak, max(selected, key=lambda v: v.value, default=None))
        self.assertEqual(result.above, tuple(v.clock for v in selected if v.value > base))

    def test_overlaps(self):
        for x in (1, 2, 3, 27, 41, 54):
            for through in (0, 1, 2, 43, 119):
                self.check_profile(x, through, x)

    def test_larger_rates(self):
        x = 11964567888947214024703
        for rate in (CLIPPED, DOUBLED):
            self.check_profile(x, 920, x, rate)
            self.check_profile(2**500+1, 270, 2**80+1, rate)

    def test_large_inputs(self):
        rng = Random(5398)
        for n in (40, 61, 80, 170, 400):
            x = rng.getrandbits(n) | (1 << (n-1))
            for c in (x, x-1, x+1, 1, 2**n+1):
                self.check_profile(x, 133, c)
        for x in (2**180-1, 2**197, 2**420+1, 3**132):
            self.check_profile(x, 666, x)

    def test_example(self):
        x = 11964567888947214024703
        m = 3967545677983671714720527338365095
        self.check_profile(x, 920, x)
        for base in (m-1, m, m+1):
            p = profile(x, 920, base)
            self.assertEqual(p.data.arrival, Clock(920, 534))
            self.assertEqual(p.carrier_peak.value, m)
            self.assertEqual(p.carrier_peak.clock.t, 144)
            self.assertEqual(len(p.above), int(base < m))
            self.assertEqual(p.levels[144].exact, base == m)
        self.assertEqual(profile(27, 70, 27).ordinary_peak, (77, 9232))

    def test_long_halving(self):
        x = (2**104+3)*2**850
        p = profile(x, 850, x)
        self.assertTrue(all(v == Level(-i, True) for i, v in enumerate(p.levels)))
        self.assertEqual(len(p.threshold_reads), 1)
        self.assertEqual(p.ordinary_peak, (0, x))

    def test_limits(self):
        for x, t, base in ((0, 1, 1), (1, -1, 1), (1, 0, 0)):
            with self.assertRaises(ValueError):
                profile(x, t, base)

"""Independent scalar checks for the all-date carrier algorithm."""

from decimal import Decimal, localcontext
from random import Random
from unittest import TestCase

from verify_carrier_windows import (
    CLIPPED, DOUBLED, ORIGINAL, Rate, Visit, _from_word, _gaps, lower_states,
    reduce_start, restore, schedule, successor, transcript, walk,
)
from verify_delay import Clock


def step(x):
    return (3*x+1)//2 if x%2 else x//2


def fails(y, rate=ORIGINAL):
    if y%2 == 0:
        return False
    count = 0
    z = y
    with localcontext() as context:
        context.prec = 60
        gamma = Decimal(3).ln()/Decimal(2).ln()
        j = 1
        while y**rate.num > 1 << (20*rate.num+rate.den*(j-1)):
            count += z%2
            z = step(z)
            gap = 99999*j-100000*count*gamma
            if abs(gap) < Decimal("1e-40"):
                raise ArithmeticError("unresolved in scalar control")
            if gap > 0:
                return False
            j += 1
    return True


def direct(x, through, rate=ORIGINAL):
    dates = []
    arrival = None
    odd = 0
    for i in range(through+1):
        if x == 1 and arrival is None:
            arrival = Clock(i, odd)
        if fails(x, rate):
            dates.append(Visit(Clock(i, odd), x))
        odd += x%2
        x = step(x)
    return dates, arrival


class CarrierTests(TestCase):
    def test_rates(self):
        for u, v in [(1, 1), (3, 4), (7, 3)]:
            with self.assertRaises(ValueError):
                Rate(u, v)
        for x in (1, 2**20+1, 2**109-1, 3**81, 11964567888947214024703):
            previous = None
            for rate in (Rate(3, 3), ORIGINAL, CLIPPED, Rate(5, 3), DOUBLED):
                expected, arrival = direct(x, 137, rate)
                data = schedule(x, 137, rate)
                self.assertEqual(data.dates, tuple(v.clock for v in expected))
                self.assertEqual(data.arrival, arrival)
                first = reduce_start(x, rate)
                if expected:
                    self.assertEqual(first, expected[0])
                if previous is not None:
                    dates, old = previous
                    self.assertTrue(set(data.dates) <= set(dates))
                    delta, y = reduce_start(old.value, rate)
                    self.assertEqual(first, Visit(Clock(delta.t+old.clock.t,
                                                       delta.d+old.clock.d), y))
                previous = data.dates, first
                for a, b in zip(data.probes, data.probes[1:]):
                    self.assertLessEqual(a.date+a.gap, b.date)
        with self.assertRaises(ValueError):
            _from_word(2**100, 7, transcript(2**100, 160), DOUBLED)

    def test_clipped_border(self):
        # For 1 mod 4 the crossing is at 2. Bracket its exact 43rd root.
        lo, hi = 1 << 20, 1 << 21
        while hi-lo > 1:
            mid = (lo+hi)//2
            if mid**43 <= 1 << 892:
                lo = mid
            else:
                hi = mid
        x = lo - (lo-1)%4
        self.assertTrue(schedule(x, 0, CLIPPED).dates)
        self.assertFalse(schedule(x+4, 0, CLIPPED).dates)
        self.assertTrue(schedule(x+4, 0, ORIGINAL).dates)
        self.assertFalse(schedule(x, 0, DOUBLED).dates)
        for y in (x, x+4):
            self.assertEqual(schedule(y, 0, CLIPPED).probes, ((0, 2, y),))
            self.assertEqual(walk(y, y, CLIPPED).visits[0], reduce_start(y, CLIPPED))

    def test_word_inverse(self):
        for size in range(10):
            for x in range(1, (1 << size)+1):
                word = transcript(x, size)
                self.assertEqual(restore(word), x % (1 << size))
        for k in (63, 129, 1049):
            x = (1 << k)-3
            self.assertEqual(restore(transcript(x, k)), x)

    def test_lower(self):
        for x in (1, 3, 27, 2**530+81, 3**198, 2**109-1, 11964567888947214024703):
            word = transcript(x, 2310)
            for m, shift in lower_states(x, word, 19):
                self.assertLessEqual(m.bit_length(), 19)
                self.assertLessEqual(m << shift, x)
                self.assertLess(x**4, 2*(m << shift)**4)
                x = step(x)

    def test_crossings(self):
        # The next-higher stack must use the height at the queried date.
        for x in range(1, 257):
            word = transcript(x, 8)
            expected = []
            for i in range(8):
                d = 0
                for j in range(1, 9-i):
                    d += word[i+j-1]
                    # Here j <= 8 and the tilt has no effect on the sign.
                    if 3**d < 2**j:
                        expected.append(j)
                        break
                else:
                    expected.append(0)
            self.assertEqual(_gaps(word, 8), expected)

    def test_direct_dates(self):
        random = Random(234)
        starts = [1, 2, 27, 2**20-1, 2**20+1, 2**21+3, 2**65-1,
                  11964567888947214024703]
        starts.extend(random.randrange(1, 1 << n) for n in (22, 40, 91) for _ in range(8))
        for x in starts:
            through = 120
            expected, arrival = direct(x, through)
            data = schedule(x, through)
            self.assertEqual(data.dates, tuple(v.clock for v in expected))
            self.assertEqual(data.arrival, arrival)
            if expected:
                self.assertEqual(reduce_start(x), expected[0])

    def test_border(self):
        # l = 2 for 1 mod 4. Straddle (2**83)**(1/4) without logs.
        from math import isqrt
        n = isqrt(isqrt(1 << 83))
        x = n - (n-1)%4
        for y in (x, x+4):
            data = schedule(y, 0)
            self.assertEqual(data.probes, ((0, 2, y),))
            self.assertEqual(bool(data.dates), y == x)
        for start in (2**512-1, 2**128+1, 3**81):
            probes = schedule(start, 1024).probes
            for a, b in zip(probes, probes[1:]):
                self.assertLessEqual(a.date+a.gap, b.date)

    def test_walk(self):
        self.assertEqual(reduce_start(2**343), Visit(Clock(343, 0), 1))
        self.assertEqual(successor(27), Visit(Clock(1, 1), 41))
        self.assertEqual(walk(1, 0).outcome, "arrival")
        self.assertEqual(walk(27, 27).outcome, "exit")
        self.assertEqual(walk(27, 27).visits[-1], Visit(Clock(1, 1), 41))
        graph = walk(27, 10000)
        self.assertEqual(graph.outcome, "arrival")
        self.assertEqual(graph.visits[-1], Visit(Clock(70, 41), 1))
        self.assertEqual(graph.visits, tuple(direct(27, 70)[0]))

    def test_validation(self):
        for x, t in ((0, 1), (-1, 0), (1, -1)):
            with self.assertRaises(ValueError):
                schedule(x, t)
            with self.assertRaises(ValueError):
                walk(x, t)
        for x in (0, 1, 2, 44):
            with self.assertRaises(ValueError):
                successor(x)

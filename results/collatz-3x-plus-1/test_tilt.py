import unittest
from collections import defaultdict
from fractions import Fraction

from verify_sync import Label, labels, spans
from verify_tilt import branch, experiment, lower, prescribe


def direct(t, x):
    count = 0
    for _ in range(t):
        odd = x & 1
        count += odd
        x = (x >> 1) * (1 + 2*odd) + 2*odd
    return count, x


def digit_tree(t, rows, ref, bias):
    """Accumulate exact masses one low bit at a time, merging equal outcomes."""
    law = {(tuple(rows), ref): Fraction(1)}
    for _ in range(t):
        nxt = defaultdict(Fraction)
        for (states, pivot), mass in law.items():
            for bit in (0, 1):
                target = branch(1, bit, pivot)
                prob = (1 + (bias if target.odd == pivot.odd else -bias))/2
                child = tuple(branch(1, bit, row) for row in states)
                nxt[child, target] += mass*prob
        law = nxt
    success = misses = distinct = 0
    for (images, pivot), mass in law.items():
        count = len(set(images))
        success += mass*(count == 1)
        misses += mass*sum(image != pivot for image in images)
        distinct += mass*count
    return success, misses, distinct


class TiltTests(unittest.TestCase):
    def test_affine(self):
        for k in (0, 1, 4, 27):
            for x in (0, 2, 13, 999):
                for a in range(5):
                    for r in range(1 << a):
                        row = Label(k, x)
                        z = (37 << a) + r
                        image = branch(a+9, z, row)
                        self.assertEqual(image, branch(9, 37, branch(a, r, row)))
                        d, y = direct(a+9, 3**k*z+x)
                        self.assertEqual(image, (d+k, y))

    def test_residual(self):
        for center in (Fraction(0), Fraction(13, 8), Fraction(12345, 7)):
            for a in range(5):
                row = Label(a, int(3**a*center)+4)
                initial = row.endpoint-3**a*center
                for i in (0, 1):
                    k, x = branch(1, i, row)
                    current = x-3**k*(center+i)/2
                    self.assertEqual(2*current, 3**(k-a)*initial + (k-a))
                    self.assertGreaterEqual(current, 0)

    def test_distribution(self):
        for t in range(8):
            for ref in (Label(0, 1), Label(2, 0), Label(5, 81)):
                for bias in (Fraction(0), Fraction(1, 10**6), Fraction(1, 5)):
                    rows = [Label(0, x) for x in range(3, 7)]
                    sample = experiment(3, 4, t, ref, bias)
                    self.assertEqual(sample, digit_tree(t, rows, ref, bias))
                    self.assertLessEqual(sample.distinct, 1+sample.misses)
                    self.assertLessEqual(1-sample.success, sample.misses)

    def test_small_example(self):
        for p, expected in [
            (Fraction(0), (Fraction(57, 2048), Fraction(2007, 512),
                           Fraction(11001, 4096))),
            (Fraction(1, 4), (Fraction(376388775, 17179869184),
                              Fraction(130616812847, 34359738368),
                              Fraction(181593203673, 68719476736))),
        ]:
            self.assertEqual(experiment(0, 4, 12, Label(2, 0), p), expected)
        weak = experiment(0, 4, 12, Label(2, 0), Fraction(1, 10**6))
        self.assertLess(weak.misses, Fraction(2007, 512))
        self.assertLess(weak.success, Fraction(57, 2048))

    def test_lower(self):
        for t in range(14):
            layer = labels(t)
            for lo, hi in spans(layer):
                if hi-lo == 1:
                    continue
                for x in range(lo, hi):
                    d = layer[x].odd
                    n, w = lower(hi-x)
                    a, b = lower(hi-x, x)
                    self.assertLessEqual(n, d)
                    self.assertEqual(n, a)
                    self.assertLessEqual(w, b)
                    self.assertLessEqual(b, t-d)
                    if n:
                        self.assertLess(3**(n-1), 1 << (t-d))
        self.assertEqual(lower(1), (0, 0))
        self.assertEqual(lower(1 << 20), (20, 31))
        self.assertEqual(lower(1 << 256).odd, 256)

    def test_classes(self):
        cases = [
            ((0, 1, 0, 0, 0), (0, 0, (0, 0))),
            ((4, 2, 3, 3, 3), (36, 6, (3, 17))),
            ((98, 5, 8, 10, 15), (22359906, 25, (10, 39365))),
            ((1680, 8, 16, 23, 33), (52189861594334864, 56, (23, 68186006063))),
        ]
        for args, result in cases:
            x, width, t, d, e = args
            output = prescribe(*args)
            self.assertEqual(output, result)
            r, h, label = output
            self.assertEqual(h, d+e)
            self.assertEqual(r % (1 << t), x)
            self.assertLess(r, 1 << h)
            for z in (0, 1, 7, 2**100+1):
                for i in range(width):
                    self.assertEqual(direct(h, r+(z << h)+i), (d, label.endpoint+3**d*z))

    def test_lifts(self):
        for t in range(1, 9):
            for lo, hi in spans(labels(t)):
                if hi-lo < 2:
                    continue
                for d, e in ((t, t), (t, t+1), (t+3, t+2), (100, 91)):
                    result = prescribe(lo, hi-lo, t, d, e)
                    self.assertEqual(prescribe(lo+(13 << t), hi-lo, t, d, e), result)
                    for i in range(hi-lo):
                        self.assertEqual(direct(d+e, result.residue+i), result.label)
                    self.assertEqual(result.label.odd, d)

    def test_invalid(self):
        for args in ((4, 0, 3, 3, 3), (2, 2, 3, 3, 3), (4, 2, 3, 2, 5),
                     (4, 2, 3, 5, 2), (-1, 1, 0, 0, 0)):
            with self.assertRaises(ValueError):
                prescribe(*args)
        with self.assertRaises(ValueError):
            lower(0)
        with self.assertRaises(ValueError):
            lower(1, -1)
        with self.assertRaises(ValueError):
            branch(1, -1, Label(0, 1))
        with self.assertRaises(ValueError):
            experiment(0, 1, 2, Label(1, 0), Fraction(1))


if __name__ == "__main__":
    unittest.main()

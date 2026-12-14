"""Direct checks of the certificate, long gaps, ordinary visits and least deadlines."""

from __future__ import annotations

from pathlib import Path
import unittest

from test_residue import first, literal
from verify_deadline import threshold
from verify_gap import Move, Pair, certificate, cover, finish, prepare, realize, reduce_gap, repeated
from verify_late import phase, prescribe, suffix


def leaves(node):
    if isinstance(node, Move):
        yield node
    else:
        for child in node:
            yield from leaves(child)


def ordinary(x: int, count: int) -> set[int]:
    seen = set()
    for _ in range(count):
        seen.add(x)
        x = 3*x+1 if x % 2 else x//2
    return seen


class GapTests(unittest.TestCase):
    def test_certificate(self):
        generated = "def certificate : Cover :=\n  " + certificate(cover())
        source = Path(__file__).resolve().parents[2] / "ConjectureLab/CollatzGapCertificate.lean"
        self.assertIn(generated + "\n\n", source.read_text())
        tree = list(leaves(cover()))
        self.assertEqual(len(tree), 327)
        indices = set()
        for k, s, m, n, r in tree:
            left, right = literal(r, s), literal(r+n, s)
            self.assertEqual((left[1], right[1], right[0]-left[0]), (k, k, m))
            self.assertTrue(0 < 20*n <= 19*m and 20*(1 << s) <= 19*3**k)
            for u in range(m, 2+3**9, 3**k):
                self.assertNotIn(u, indices)
                indices.add(u)
        self.assertEqual(indices, set(range(2, 2+3**9)))

    def test_lift(self):
        for m in (2, 13, 44, 1297, 19_682, 10**30+151):
            n, s, r = reduce_gap(m)
            self.assertTrue(0 < 20*n <= 19*m)
            u, a = literal(r, s)
            v, b = literal(r+n, s)
            self.assertEqual((v-u, a), (m, b))

    def check_pair(self, p):
        self.assertEqual(literal(p.x, p.t), (p.z, p.a))
        self.assertEqual(literal(p.x+1, p.t), (p.w, p.b))
        self.assertTrue(0 <= p.x < 1 << p.t)

    def test_every_distance(self):
        for m in [*range(1, 100), 10**5, 2**47+23]:
            pair = realize(m)
            self.check_pair(pair)
            self.assertEqual((pair.w-pair.z, pair.a), (m, pair.b))
            self.assertLessEqual(pair.a, 126*(m-1).bit_length())

    def test_imbalance(self):
        for h in range(8):
            for g in (1, 2, 4, 5, 7, 8, 53):
                pair = prepare(h, g)
                self.check_pair(pair)
                self.assertEqual((pair.a-pair.b, pair.gap), (h, g))

    def test_blocks(self):
        for length in range(2, 7):
            for short in (False, True):
                seed = repeated(length, 0, short=short)
                for turns in (1, 5, 19):
                    p = repeated(length, turns, short=short)
                    self.check_pair(p)
                    self.assertEqual(p.gap, seed.gap)
                    self.assertEqual((p.a, p.b), (seed.a+turns, seed.b+turns))
                    self.assertEqual(p.x % (1 << seed.t), seed.x)
                    self.assertEqual(p.t, seed.t + length*turns)
                    for start in (p.x, p.x+1):
                        z = literal(start, seed.t)[0]
                        for _ in range(turns):
                            self.assertEqual(z % 2, 1)
                            self.assertEqual((3*z+1) % (1 << length), 0)
                            z = (3*z+1) >> length
                    q = finish(p)
                    self.check_pair(q)
                    self.assertEqual((q.z, q.a), (q.w, q.b))
                    self.assertEqual(q.x % (1 << p.t), p.x)

    def test_inverse_phase(self):
        for n in range(1, 8):
            for j in range(2*3**(n-1)):
                self.assertEqual(phase(pow(2, j, 3**n), n), j)
        for m in range(12):
            z = suffix(m)
            self.assertEqual(literal(z, 6*m), (4, m))
            self.assertNotEqual(z % 3, 0)

    def test_prescribed_arrivals(self):
        p = Pair().extend(3, 4)
        for d in range(2, 14):
            minimum = prescribe(p, d).time
            for time in range(minimum, minimum+9):
                x = prescribe(p, d, time).expand()
                self.assertEqual(first(x), (time-d, d))
                self.assertEqual(first(x+1), first(x))

    def test_late_example(self):
        prefix = repeated(4, 2, short=True)
        visit = prescribe(finish(prefix), 9, 220)
        x = visit.expand()
        self.assertEqual(x, 167200585004440993969920152675644008024986045049547461916199)
        self.assertEqual(first(x), (211, 9))
        self.assertEqual(first(x+1), (211, 9))
        self.assertEqual(prefix.t, 19)
        self.assertTrue(ordinary(x, 19).isdisjoint(ordinary(x+1, 19)))
        left = {literal(x, i)[0] for i in range(20)}
        self.assertTrue(left.isdisjoint(literal(x+1, i)[0] for i in range(20)))

    def test_symbolic(self):
        visit = prescribe(finish(repeated(3, 10)), 50)
        self.assertEqual(visit.time, 478598658461235059180321)
        p = visit.prefix
        q = 3**(p.a+1)
        self.assertLess(visit.j, visit.k)
        self.assertEqual((pow(2, visit.k, q)*visit.v-pow(2, visit.j, q)-3*p.z) % q, 0)

    def test_thresholds(self):
        states = [1, 5, 15, 36, 84, 180, 374, 770, 1588, 3224, 6541, 13389,
                  27554, 56657, 116542]
        for d, h in enumerate([1, 3, 7, 13, 16, 25, 30, 35, 40, 45, 50, 55, 67, 70, 87]):
            row = threshold(d)
            self.assertEqual(row.threshold, h)
            self.assertEqual(row.states, states[d])
            x = row.witness
            a, b = literal(x, h-1), literal(x+1, h-1)
            self.assertNotEqual(a, b)
            self.assertLessEqual(max(a[1], b[1]), d)
            if d <= 4:
                for y in range(1, (1 << h)+1):
                    left, right = literal(y, h), literal(y+1, h)
                    if max(left[1], right[1]) <= d:
                        self.assertEqual(left, right)
        self.assertEqual(threshold(12).witness, 52898986706672549888)

    def test_invalid(self):
        for function, args in ((realize, (0,)), (threshold, (-1,)), (phase, (3, 2)),
                               (prepare, (3, 9)), (repeated, (1, 10)), (suffix, (-1,)),
                               (prescribe, (Pair(), 1)), (prescribe, (Pair().extend(3, 4), 1))):
            with self.assertRaises(ValueError):
                function(*args)


if __name__ == "__main__":
    unittest.main()

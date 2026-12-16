"""Checks against direct shortcut paths and symbolic very long inputs."""

from unittest import TestCase, main

from test_prefix_clocks import reference
from verify_delay import Clock
from verify_odd_budget import (_rows, continue_to_one, limit, majority, predict,
                               query, state)


def direct(x, t):
    u = 0
    for _ in range(t):
        if x & 1:
            x = 3*x+1
            u += 1
        x >>= 1
    return x, u


def top(x, p):
    return x >> max(0, x.bit_length()-p)


class OddBudgetTests(TestCase):
    def test_endpoint(self):
        for x in range(1, 4096):
            n = x.bit_length()
            z, u = direct(x, n-1)
            for m in {u, u+1}:
                w = top(x, limit(m))
                got = state(n, w, m)
                self.assertIsNotNone(got, (x, m))
                self.assertEqual(got[:2], (z, u), (x, m))
                self.assertLessEqual(got.bits, w.bit_length())

    def test_first(self):
        for x in range(1, 512):
            c, _ = reference(x)
            for m in (c.d, c.d+1):
                n = x.bit_length()
                got = predict(n, top(x, limit(m)), m)
                self.assertEqual(got.clock, c, (x, m))
                z, a = direct(x, n-1)
                tail = c.time - (n-1+a)
                self.assertEqual(continue_to_one(n, x, a, tail).clock, c)
                if tail:
                    self.assertIsNone(continue_to_one(n, x, a, tail-1))

    def test_promised_rows(self):
        # Place up to four odd inputs at arbitrary positions. Over a binary
        # residue class of length t each word occurs at exactly one start.
        from itertools import combinations

        for m in range(5):
            r = limit(m)-1
            self.assertGreaterEqual(r, 3*m)
            t = r+6
            modulus = 1 << t
            for pos in combinations(range(t), m):
                offset = sum(3**i << j for i, j in enumerate(reversed(pos)))
                x = modulus + ((-offset * pow(3, -m, modulus)) % modulus)
                z, u = direct(x, t)
                self.assertEqual(u, m)
                w = x >> 6
                first = next(_rows(w, m))
                self.assertEqual(first[1:], (z, u), (pos, w))
                for p in range(3*m+1, r+2):
                    ans = state(t+1, top(x, p), m)
                    if ans is not None:
                        self.assertEqual(ans[:2], (z, u), (p, pos, w))
                self.assertEqual(state(t+1, w, m)[:2], (z, u))

    def test_guard_decoder(self):
        for y in (1, 2, 3, 5, 15, 20, 21, 27, 73, 97, 225, 713):
            z, u = direct(y, y.bit_length()-1)
            for m in (u, u+1, u+3):
                p = (2*m+1)*((3**m).bit_length()+1)+1
                n = y.bit_length()+2**160
                w = y << (p-y.bit_length())
                self.assertEqual(majority(n, w, m)[:2], (z, u))
                self.assertEqual(state(n, w, m)[:2], (z, u))

    def test_disagreement_requires_more_bits(self):
        # Two actual completions, each within the promise, give both rows.
        self.assertEqual(list(_rows(0x3a0, 3)), [(0, 17, 2), (3, 49, 3)])
        self.assertEqual(direct(1856, 10), (17, 2))
        self.assertEqual(direct(1857, 10), (49, 3))
        self.assertIsNone(state(11, 0x3a0, 3))
        for x in (1856, 1857):
            self.assertEqual(state(11, x, 3)[:2], direct(x, 10))

    def test_astronomical_odd(self):
        # x=(41*2**k-1)/3 is odd. At k it enters 41=T(27).
        k = 2**160+1
        n = k+4
        for m in (3, 4, 41):
            p = limit(m)
            w = (41 << (p-4))//3
            want = Clock(k+69, 41)
            calls = []

            def bit(i):
                self.assertTrue(1 <= i <= p)
                calls.append(i)
                return (w >> (p-i)) & 1

            result = query(n, m, bit)
            self.assertEqual(calls, list(range(1, result.bits+1)))
            self.assertEqual(result[:2], (47, 3))
            self.assertEqual(continue_to_one(n, w, m, 104).clock, want)
            self.assertIsNone(continue_to_one(n, w, m, 103))
            if m == 41:
                self.assertEqual(predict(n, w, m).clock, want)

    def test_unbounded_runs(self):
        # x=1+4**j*(2**v-1)/3**j has word (10)**j followed by v zeroes.
        for j in (1, 2, 3, 5, 10, 15, 21, 37, 64, 101):
            f = 3**j
            v = 2**100*(2*f//3)
            b = f.bit_length()-1
            n = v+2*j-b
            p = limit(j)
            w = (1 << (p+b))//f
            self.assertEqual(w.bit_length(), p)
            self.assertEqual(predict(n, w, j).clock, Clock(v+2*j, j))
            self.assertEqual(state(n, w, j)[:2], (1 << (b+1), j))

    def test_length_translation(self):
        for x in (3, 7, 13, 19, 27, 51, 137, 871, 6171):
            c, _ = reference(x)
            _, a = direct(x, x.bit_length()-1)
            k = 2**100
            n = k+x.bit_length()
            w = x << (limit(a)-x.bit_length())
            self.assertEqual(continue_to_one(n, w, a, c.time).clock,
                             Clock(c.t+k, c.d))

    def test_zero_and_invalid(self):
        self.assertEqual(limit(0), 1)
        for n in (1, 5, 2**160):
            self.assertEqual(predict(n, 1, 0).clock, Clock(n-1, 0))
        self.assertIsNone(state(100, 1, 1))
        self.assertIsNone(predict(2, 3, 1))
        self.assertIsNone(majority(200, 3, 4))
        for args in ((0, 1, 1), (3, 0, 1), (1, 2, 0), (3, 4, -1)):
            for fn in (state, predict, majority):
                with self.assertRaises(ValueError):
                    fn(*args)
        with self.assertRaises(ValueError):
            query(1, 0, lambda _: 0)
        with self.assertRaises(ValueError):
            query(3, 1, lambda _: 2)
        with self.assertRaises(ValueError):
            continue_to_one(3, 7, 2, -1)
        with self.assertRaises(ValueError):
            limit(-1)


if __name__ == "__main__":
    main()

"""Check binary compression against explicit words and ordinary first hits."""

from itertools import combinations
import unittest

from verify_delay import Clock
from verify_offset_graph import (
    at_count, block_width, bounded, cube_root, dense, leading_guess, pattern,
    pattern_blocks, pattern_graph, run_test, scaled, set_bits, split_pattern, valuation,
)


def literal(x: int) -> Clock:
    t = d = 0
    while x != 1:
        if x % 2:
            x = 3*x + 1
            d += 1
        else:
            x //= 2
            t += 1
        if t+d > 10_000:
            raise AssertionError("reference budget exhausted")
    return Clock(t, d)


def encode(positions: tuple[int, ...]) -> int:
    w = 0
    for p in positions:
        w = 3*w + (1 << p)
    return w


class OffsetTests(unittest.TestCase):
    def test_all_short_words(self):
        for t in range(8):
            for d in range(t+2):
                allowed = {encode(word) for word in combinations(range(t), d)}
                for c in range(max(allowed, default=0)+3):
                    self.assertEqual(dense(t, d, c), c in allowed, (t,d,c))
                    self.assertEqual(pattern_graph(t, d, c), c in allowed, (t,d,c))
                    self.assertEqual(pattern(t, d, c), c in allowed, (t,d,c))

    def test_split(self):
        for t in range(10):
            for d in range(t+1):
                for word in combinations(range(t), d):
                    c = encode(word)
                    z = c*pow(3**d, -1, 1 << t)
                    self.assertEqual(split_pattern(t, z), (d, c))
                    self.assertEqual(split_pattern(t, z-(17 << t)), (d, c))
        with self.assertRaises(ValueError):
            split_pattern(-1, 0)

    def test_block_boundaries(self):
        def blocks(c: int, d: int):
            width = block_width(d)
            return [(i, v) for i in range((c.bit_length()+width-1)//width)
                    if (v := c >> (i*width) & ((1 << width)-1))]

        for d in range(1, 7):
            w = block_width(d)
            places = [0, 1, w-1, w, w+1, 2*w-1, 2*w, 3*w-1, 4*w+1]
            for bits in combinations(places, d):
                value = encode(bits)
                for cut in (bits[-1], bits[-1]+1, bits[-1]+2*w+1):
                    for c in (value, value-1, value+(1 << w)):
                        expected = dense(cut, d, c)
                        self.assertEqual(pattern_blocks(cut, d, blocks(c, d)), expected,
                                         (cut, d, c))
                        self.assertEqual(pattern(cut, d, c), expected)

    def test_address_without_expansion(self):
        index = 2**160+1
        w = block_width(3)
        # Positions 0, w*index, 2*w*index+1.
        digits = [(0, 9), (index, 3), (2*index, 2)]
        end = 2*w*index+2
        self.assertTrue(pattern_blocks(end, 3, digits))
        self.assertFalse(pattern_blocks(end-1, 3, digits))
        self.assertFalse(pattern_blocks(end, 3, [(0, 1), *digits[1:]]))
        self.assertTrue(pattern_blocks(end, 0, []))
        self.assertFalse(pattern_blocks(end, 0, [(0, 1)]))
        for invalid in [[(0, 0)], [(-1, 1)], [(2, 1), (2, 1)], [(1, 1 << w)],
                        [(1, 1), (0, 2)], [(i, 1) for i in range(7)]]:
            self.assertFalse(pattern_blocks(end, 3, invalid))

    def test_large_exact_counts(self):
        for x in (27, 97, 2**70-1, 11964567888947214024703):
            c = literal(x)
            self.assertEqual(at_count(x, c.d), c)
            self.assertIsNone(at_count(x, c.d+1))
            self.assertIsNone(at_count(x, c.d-1))
            self.assertEqual(bounded(x, c.d+7), c)
            self.assertIsNone(bounded(x, c.d-1))
        self.assertEqual(bounded(159, 18, graph=True), Clock(36, 18))

    def test_one_product(self):
        for x in [*range(1, 350), 1 << 1024, (2**1024-1)//3, 1723519]:
            s = x.bit_length()-1
            want = literal(x)
            for m in {0, 1, 3, 8, want.d, want.d+1}:
                width = block_width(m)
                neg, low = divmod(-x*3**m, 1 << s)
                data = [(i, v) for i in range(1+s//width)
                        if (v := low >> (i*width) & ((1 << width)-1))]
                answer = want if want.d <= m else None
                self.assertEqual(scaled(s, m, -neg, data), answer)
                self.assertEqual(bounded(x, m), answer)

    def test_scaled_astronomical(self):
        k = 2**160+1
        for m in (3, 40, 41, 48):
            width = block_width(m)
            # 3**m x = 3**(m-1)*(41*2**k-1).
            c = 3**(m-1)
            top = (41*c+7)//8
            high = (8*top-41*c) << (k % width)
            mask = (1 << width)-1
            blocks = [(0, c), (k//width, high & mask)]
            if high >> width:
                blocks.append((k//width+1, high >> width))
            self.assertEqual(scaled(k+3, m, top, blocks),
                             Clock(k+69, 41) if m >= 41 else None)
        for args in [(-1, 1, 3, []), (2, -2, 3, []), (3, 1, 2, []),
                     (3, 1, 6, []), (3, 1, 3, [(0, 3)]), (3, 1, 4, [(0, 8)]),
                     (3, 1, 4, [(0, 1)]), (3, 1, 4, [(0, 2), (0, 1)])]:
            with self.assertRaises(ValueError):
                scaled(*args)

    def test_forced_gap(self):
        for positions in [(0, 10), (0, 10000), (0, 1, 4000, 4001, 10000),
                          (43, 44, 48, 200, 201, 12345)]:
            d = len(positions)
            c = encode(positions)
            self.assertTrue(pattern(positions[-1]+1, d, c))
            self.assertFalse(pattern(positions[-1], d, c))
        # Changing 3 to 1 destroys the required factor of 3 in the low part.
        self.assertFalse(pattern(10001, 2, (1 << 10000)+1))
        # Carries can pass through a short zero run.
        self.assertEqual(encode((0, 3, 5)), 65)
        self.assertTrue(pattern(6, 3, 65))

    def test_gap_boundary(self):
        for s in (17, 18, 19, 20):
            for low in range(1, 32, 2):
                for high in (1, 2, 3, 5, 7, 11):
                    c = low + (high << s)
                    self.assertEqual(pattern(s+4, 3, c), dense(s+4, 3, c))

    def test_budgets(self):
        for x in range(1, 257):
            c = literal(x)
            for d in range(8):
                self.assertEqual(at_count(x, d), c if d == c.d else None)
            self.assertEqual(bounded(x, 7), c if c.d <= 7 else None)
        self.assertEqual(at_count(159, 18), Clock(36, 18))
        self.assertIsNone(at_count(2, 1))
        self.assertIsNone(at_count(1, 1))

    def test_leading_bits(self):
        for x in range(1, 4097):
            c = run_test(x)
            if c is not None:
                self.assertEqual(c, literal(x))
        # Two separated odd inputs. No forward orbit is needed for the test.
        z = ((1 << 4094)-1)//3
        x = ((z << 4096)-1)//3
        self.assertEqual(leading_guess(x), Clock(8190, 2))
        self.assertEqual(run_test(x), Clock(8190, 2))
        self.assertEqual(bounded(x, 2), Clock(8190, 2))
        self.assertIsNone(bounded(x, 1))
        self.assertEqual(run_test(x << 51), Clock(8241, 2))
        self.assertEqual(run_test(1 << 65536), Clock(65536, 0))
        self.assertEqual(run_test(1), Clock(0, 0))

    def test_helpers(self):
        self.assertEqual(set_bits((1 << 5000) + 9), [0, 3, 5000])
        self.assertEqual(valuation(3**51 * 16, 3), 51)
        self.assertEqual(valuation(3**51 * 16, 2), 4)
        for n in (1, 2, 3, 7, 11, 1000, 1 << 60):
            self.assertEqual(cube_root(n**3-1), n-1)
            self.assertEqual(cube_root(n**3), n)
            self.assertEqual(cube_root(n**3+1), n)
        for f, args in ((at_count, (0,1)), (bounded, (1,-1)), (run_test, (-1,)),
                        (leading_guess, (4,)), (leading_guess, (3,0)),
                        (run_test, (1,0)), (cube_root, (-1,)), (set_bits, (-1,)),
                        (valuation, (0,2)), (valuation, (2,1))):
            with self.assertRaises(ValueError):
                f(*args)


if __name__ == "__main__":
    unittest.main()

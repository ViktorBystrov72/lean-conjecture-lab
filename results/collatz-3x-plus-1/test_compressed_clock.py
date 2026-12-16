"""Compressed inputs, exact carry maps, and ordinary first-visit checks."""

from itertools import product
from random import Random
from unittest import TestCase, main

from verify_compressed_clock import BlockTable, Cut, Grammar, Overflow, bounded, first
from verify_delay import Clock
from verify_marked_jump import deadline


def literal(x, budget):
    n = x.bit_length()
    positions = []
    for i in range(n-1):
        if x & 1:
            if len(positions) == budget:
                return Overflow(n, i, budget)
            positions.append(i)
            x = 3*x+1
        x //= 2
    return Cut(n, x, tuple(positions))


class CompressedClockTests(TestCase):
    def test_all_links(self):
        g = Grammar()
        for size in range(1, 9):
            for bits in product("01", repeat=size):
                text = "".join(bits)
                root = g.literal(text)
                for b, m in ((1, 0), (1, 1), (3, 0), (5, 1)):
                    # Keep the explicit truth table independent of the grammar traversal.
                    gram = Grammar()
                    i = gram.literal(text)
                    table = BlockTable(gram, i, b, m)
                    for r in range(table.bound):
                        x = r-table.shift+table.c*int(text, 2)
                        y, rem = divmod(x, 1 << size)
                        want = None if rem else table.shift+y
                        self.assertEqual(table._apply(i, r), want, (text, r, b, m))
                self.assertEqual(g.nodes[root].length, size)

    def test_short_quotients(self):
        for a in range(1, 1025):
            g = Grammar()
            root = g.literal(format(a, "b"))
            for b in (1, 3, 5, 9, 29, 127):
                if a < b:
                    continue
                x = a//b
                for budget in (0, 1, 3, 6):
                    got = BlockTable(g, root, b, budget).cut()
                    self.assertEqual(got, literal(x, budget), (a, b, budget))
                    ref = deadline(x, x.bit_length()+3*budget)
                    self.assertEqual(first(got, budget),
                                     ref if ref and ref.d <= budget else None)

    def test_reused_and_unbalanced(self):
        rng = Random(103)
        for _ in range(150):
            g = Grammar()
            words = ["0", "1"]
            for _ in range(35):
                i = rng.randrange(len(words))
                j = rng.randrange(len(words))
                self.assertEqual(g.join(i, j), len(words))
                words.append(words[i]+words[j])
            root = g.join(1, len(words)-1)
            a = int("1"+words[-1], 2)
            b = rng.randint(1, min(10001, a)) | 1
            if b > a:
                b = 1
            self.assertEqual(g.residue(root, b), a % b)
            for m in (1, 5, 15, 50):
                self.assertEqual(BlockTable(g, root, b, m).cut(), literal(a//b, m))

    def test_symbolic_odd(self):
        k = 2**160+1
        gram = Grammar()
        root = gram.word(["101001", f"0^{k}"])
        self.assertLess(len(gram.nodes), 200)
        for m in (3, 4, 40, 41):
            c = BlockTable(gram, root, 3, m).cut()
            self.assertEqual(c, Cut(k+4, 47, (0, k, k+2)))
            self.assertEqual(first(c, m), Clock(k+69, 41) if m >= 41 else None)
        overflow = BlockTable(gram, root, 3, 2).cut()
        self.assertEqual(overflow, Overflow(k+4, k+2, 2))
        with self.assertRaises(ValueError):
            first(overflow, 3)

    def test_repeated_nonconstant_input(self):
        # (10)^j becomes (4^j-1)/3 after a single halving, then a power of two.
        for j in (1, 2, 5, 1000, 2**150, 2**4096+1):
            g = Grammar()
            root = g.word([f"10^{j}"])
            self.assertEqual(bounded(g, root, 1, 1),
                             Clock(1, 0) if j == 1 else Clock(2*j+1, 1))

    def test_repeated_parities(self):
        for j in (1, 2, 5, 21, 64, 101):
            f = 3**j
            v = 2**100*(2*f//3)
            # A = 4^j*(2^v-1)+3^j, with the low part shorter than 2j+1 bits.
            g = Grammar()
            root = g.word([f"1^{v}", format(f, f"0{2*j}b")])
            self.assertEqual(g.residue(root, f), 0)
            self.assertEqual(bounded(g, root, f, j), Clock(v+2*j, j))
            self.assertIsNone(bounded(g, root, f, j-1))

    def test_invalid(self):
        g = Grammar()
        for terms in ([], [""], ["1002"], ["11^-1"], ["0^0"], ["11^"], ["1^2^3"]):
            with self.assertRaises(ValueError):
                g.word(terms)
        for root, b, m in [(0, 1, 0), (1, 3, 1), (1, 2, 0), (1, 0, 0),
                           (g.word(["0101"]), 1, 1), (1, 1, -1), (-1, 1, 1)]:
            with self.assertRaises(ValueError):
                bounded(g, root, b, m)


if __name__ == "__main__":
    main()

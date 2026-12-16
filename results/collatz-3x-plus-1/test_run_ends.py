"""Compare affine residue counts with literal shortcut iteration."""

from __future__ import annotations

import unittest

from verify_run_ends import classes, tail


def literal(n: int, b: int) -> tuple[int, int]:
    count = 0
    for _ in range(b):
        if n % 2:
            count += 1
            n = 3*n+1
        n //= 2
    return count, n


def step(n: int) -> int:
    return 3*n+1 if n % 2 else n//2


class RunEndTests(unittest.TestCase):
    def test_affine_offsets(self):
        for b in (0, 2, 5, 8, 13, 19):
            for w in range(1, 2049):
                d, c = tail(w, b)
                for j in (0, 1, 2**80+9):
                    z = w+(1 << b)*j
                    a, n = literal(z-1, b)
                    self.assertEqual(d, a)
                    self.assertEqual((n+1) << b, 3**d*z+c)

    def test_direct_counts(self):
        # Index the original trajectory first, then solve for the rival by a
        # modular inverse. No offset recurrence enters this calculation.
        b = 19
        masks = classes(b)
        size = 1 << b
        covered = set()
        expected = [145517, 28890, 15106, 1322, 678, 34, 17]
        for h in range(1, b+1):
            power = 3**h
            inverse = pow(power, -1, size)
            count = 0
            for original in range(1, size, 2):
                z = original*inverse % size
                a, target = literal(power*z-1, b)
                d, partner = literal(z-1, b)
                hit = d == a+h and partner == target
                if hit != (original in masks[h]):
                    self.fail((h, original, z, target, partner))
                count += hit
            self.assertEqual(count, expected[h-1] if h <= len(expected) else 0)
            covered.update(masks[h])
            want = 145517 if h < 3 else 145982 if h < 5 else 145996
            self.assertEqual(len(covered), want)

    def test_first_neighbors(self):
        for r in range(1, 13):
            for q in range(1, 201, 2):
                x = (1 << r)*q-1
                u, v = x, x-1
                for i in range(2*r+1):
                    self.assertNotEqual(u, v)
                    if i % 2 == 0 and i < 2*r:
                        self.assertEqual(u, v+1)
                    u, v = step(u), step(v)
                self.assertEqual(u == v, 3**r*q % 4 == 1)

    def test_synchronized_shifts(self):
        for h, words in enumerate(classes(9)):
            for residue in words:
                for r in (h, h+1, h+4):
                    q = (residue*pow(3**r, -1, 512)) % 512
                    x = (1 << r)*q-1
                    other = x+1-2**h
                    small = other >> h
                    self.assertTrue(0 < small < x)
                    t = 2*r+9+literal(3**r*q-1, 9)[0]
                    for j in range(t):
                        x = step(x)
                        other = step(other)
                        if j >= h:
                            small = step(small)
                    self.assertEqual(x, other)
                    self.assertEqual(x, small)


if __name__ == "__main__":
    unittest.main()

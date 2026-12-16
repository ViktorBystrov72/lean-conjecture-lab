"""Independent checks of the common-prefix construction."""

from unittest import TestCase, main

from test_odd_budget import direct
from verify_delay import Clock
from verify_marked_jump import deadline
from verify_odd_family import lift_odd, member, predecessor, verify


class OddFamilyTests(TestCase):
    def test_predecessors(self):
        for y in range(1, 100):
            if y % 3:
                for bit in (0, 1):
                    w, e = predecessor(y, bit)
                    self.assertEqual(w % 3, bit+1)
                    self.assertEqual(w % 2, 1)
                    self.assertEqual(direct(w, e), (y, 1))
                    self.assertTrue(1 <= e <= 6)
                for size in range(8, 16):
                    x = lift_odd(y, size)
                    self.assertEqual(direct(x, size), (y, 2))
                    self.assertEqual(x & 1, 1)

    def test_entire_small_tree(self):
        for length, copies, a in [(3, 3, 4), (3, 12, 8), (4, 7, 3), (4, 5, 6)]:
            seen = set()
            for index in range(1 << a):
                row = member(length, copies, a, index=index)
                self.assertNotIn(row.start, seen)
                seen.add(row.start)
                self.assertTrue(row.start % 3)
                self.assertEqual(row.start >> row.omitted, row.prefix)
                self.assertEqual(row.start.bit_length(), row.omitted+length*copies+1)
                self.assertEqual(direct(row.start, row.path.t), (row.endpoint, a+copies))
                self.assertEqual(row.path.t, row.start.bit_length()-1)

    def test_shared_ends_and_clocks(self):
        for padding in (0, 8, 33, 120):
            rows = [member(3, 12, a, width=72, index=i, odd_padding=padding)
                    for a in (4, 8, 12) for i in (0, 1, 7)]
            self.assertEqual(len({r.prefix for r in rows}), 1)
            self.assertEqual(len({r.start.bit_length() for r in rows}), 1)
            self.assertEqual(len({r.start for r in rows}), len(rows))
            clocks = {}
            for r in rows:
                if padding:
                    self.assertEqual((3*r.start+1) % (1 << (padding-7)), 0)
                clock = verify(r, 1024)
                self.assertIsNotNone(clock)
                self.assertEqual(deadline(r.start, r.path.time+1024), clock)
                self.assertEqual(verify(r, clock.time-r.path.time), clock)
                self.assertIsNone(verify(r, clock.time-r.path.time-1))
                self.assertEqual(clocks.setdefault(r.endpoint, clock), clock)
            self.assertGreaterEqual(len(set(clocks.values())), 2)

    def test_large_index(self):
        row = member(3, 101, 256, index=(1 << 256)-1, odd_padding=31)
        self.assertEqual(row.path, Clock(6*256+303+31, 256+101+2))
        self.assertEqual(direct(row.start, row.path.t), (row.endpoint, row.path.d))

    def test_validation(self):
        for args in ((2, 1, 1), (3, 0, 4), (3, 1, 0), (3, 1, 2)):
            with self.assertRaises(ValueError):
                member(*args)
        for kwargs in (dict(width=23), dict(index=-1), dict(index=16),
                       dict(v=5), dict(v=1), dict(odd_padding=7)):
            with self.assertRaises(ValueError):
                member(3, 1, 4, **kwargs)
        for f, args in [(predecessor, (3, 1)), (predecessor, (5, 2)),
                        (lift_odd, (6, 10)), (lift_odd, (1, 7)),
                        (verify, (member(3, 1, 4), -1))]:
            with self.assertRaises(ValueError):
                f(*args)


if __name__ == "__main__":
    main()

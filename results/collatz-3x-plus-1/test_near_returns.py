"""Independent checks of odd windows, arithmetic covers and ordinary clocks."""

from __future__ import annotations

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from verify_four_counts import CAP, FLOOR, edge, joined, words


ROOT = Path(__file__).resolve().parent


def trajectory(x: int) -> list[int]:
    path = [x]
    while path[-1] != 1:
        if len(path) > 10000:
            raise AssertionError("unresolved test start")
        x = 3*x + 1 if x % 2 else x//2
        path.append(x)
    return path


class NearReturnTests(unittest.TestCase):
    def test_record_traces(self):
        for x, odd, exit_time, fall, peak, arrival in [
            (15480987123419007410171, 78, 202, 202, 108, 759),
            (4542633222632124383995, 51, 130, 706, 272, 1300),
            (7222367648215189479419, 50, 130, 130, 108, 1704),
        ]:
            path = trajectory(x)
            self.assertEqual(len(path)-1, arrival)
            self.assertEqual(path.index(max(path)), peak)
            self.assertEqual(next(i for i, y in enumerate(path) if y < x), fall)
            outside = next(i for i, y in enumerate(path)
                           if y % 2 and not (x <= y and 10*y <= 31*x))
            self.assertEqual(outside, exit_time)
            self.assertEqual(sum(y % 2 for y in path[:outside]), odd)

    def test_meet_before_descent(self):
        x, z = 4542633222632124383995, 3453457177832849714407
        path = trajectory(x)
        self.assertLess(z, x)
        self.assertEqual(path[32], 4*z+1)
        self.assertEqual(path[35:], trajectory(z)[1:])
        self.assertEqual(min(path[:706]), x)

    def test_intercepts(self):
        for back in (False, True):
            for w in words(back, 14):
                x, y, dx, dy = edge(back, 14, w)
                self.assertLessEqual(w.cap, CAP)
                self.assertGreater(w.cap, FLOOR)
                for j in (0, 1, 2**70+3):
                    start, target = x+dx*j, y+dy*j
                    if back:
                        start, target = target, start
                    t = 0
                    for _ in range(14):
                        v = 3*start+1
                        g = (v & -v).bit_length()-1
                        self.assertIn(g, (1, 2))
                        start = v >> g
                        t += g
                    self.assertEqual((start, t), (target, w.t))

    def test_join(self):
        for back in (False, True):
            for length in (6, 11, 17):
                paths = tests = 0
                for w in words(back, length):
                    x, _, dx, _ = edge(back, length, w)
                    first = FLOOR + (x-FLOOR) % dx
                    tests += 1 + (w.cap-1-first)//dx
                    paths += 1
                for left in (1, length//2, length-1):
                    self.assertEqual(joined(back, left, length-left), (paths, tests))

    def test_full_counts(self):
        self.assertEqual(joined(False), (2189656191, 3568921182))
        self.assertEqual(joined(True), (1340886193, 971836216))

    @unittest.skipUnless(shutil.which("c++"), "no C++ compiler")
    def test_anchor_shard(self):
        with tempfile.TemporaryDirectory() as base:
            exe = Path(base) / "windows"
            compiler = ["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror"]
            supported = subprocess.run(
                [*compiler, "-x", "c++", "-", "-fsyntax-only"], check=False, text=True,
                input="__uint128_t n;", capture_output=True,
            )
            if supported.returncode:
                self.skipTest("compiler has no unsigned 128-bit integers")
            subprocess.run([*compiler, str(ROOT / "verify_four_windows.cpp"), "-o", exe],
                           check=True)
            bad = subprocess.run([exe, "0", "0"], capture_output=True, text=True, check=False)
            self.assertNotEqual(bad.returncode, 0)
            output = subprocess.check_output([exe, "0", "128"], text=True)
            self.assertEqual(output.splitlines(), [
                "forward 0 128 prefixes 485 paths 15125506 tested 24421475 "
                "reached_one 24421475 latest_arrival 1730 8398866186844411193179",
                "backward 0 128 prefixes 297 paths 11822849 tested 8741003 "
                "reached_one 8741003 latest_arrival 1497 38261303967917023481071",
            ])


if __name__ == "__main__":
    unittest.main()

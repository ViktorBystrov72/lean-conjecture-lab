"""Cross-check bounded inverse search against all smaller forward starts."""

from __future__ import annotations

from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from verify_long_runs import first, partner, trace


def advance(y: int) -> int:
    return 3*y+1 if y % 2 else y//2


class LongRunTests(unittest.TestCase):
    def test_forward_visitors(self):
        for x in range(2, 80):
            path, drop = trace(x)
            for budget in (0, 1, 2, 5, 9):
                visited = {}
                for z in range(1, x):
                    y = z
                    for j in range(budget+1):
                        visited[y] = min(visited.get(y, (j, z)), (j, z))
                        y = advance(y)
                for y in path[:drop+1]:
                    self.assertEqual(partner(x, y, budget), visited.get(y),
                                     (x, y, budget))
                expected = next((i, *visited[y]) for i, y in enumerate(path) if y in visited)
                self.assertEqual(first(path, budget), expected, (x, budget))
                self.assertLessEqual(expected[0], drop)
                if budget == 0:
                    self.assertEqual(expected[0], drop)

    def test_records(self):
        for n, t, j, z, drop, peak, arrival in [
            (11964567888947214024703, 1113, 1, 8661228672257528382529, 1115, 446, 1454),
            (34109624066557050093567, 1116, 1, 18519134374972291717767, 1117, 321, 1745),
            (26645914520182146990079, 739, 1, 10929497364041410908577, 740, 215, 2060),
            (37420834612511261065215, 1, 19, 35042464237047582378399, 1153, 112, 1970),
        ]:
            path, d = trace(n)
            self.assertEqual((d, path.index(max(path)), len(path)-1), (drop, peak, arrival))
            self.assertEqual(path[96]+1, 3**48*((n+1)//2**48))
            self.assertEqual(first(path), (t, j, z))
            self.assertEqual(trace(z)[0][j:], path[t:])

    def test_affine_lift(self):
        for i in (0, 1, 3, 2**90+7):
            x = 11964567888947214024703+2**684*3**7*i
            u = 8661228672257528382529+4*3**437*i
            path = [x]
            for _ in range(1115):
                path.append(advance(path[-1]))
            self.assertEqual((x % 32, x % 9), (31, 7))
            self.assertEqual(path[1110], 4*u+1)
            self.assertEqual(path[1113], advance(u))
            self.assertEqual(path[1115], 6495921504193146286897+3**438*i)
            self.assertEqual(min(path[:-1]), x)
            self.assertLess(path[-1], x)

    def test_overflow_replay(self):
        path, d = trace(25984515878906515947519)
        self.assertGreaterEqual(max(path), 2**128)
        self.assertEqual((d, len(path)-1, path[-1]), (841, 1212, 1))

    def test_no_descent_from_one(self):
        with self.assertRaises(ValueError):
            trace(1)

    @unittest.skipUnless(shutil.which("c++"), "no C++ compiler")
    def test_visitor_budgets(self):
        source = Path(__file__).with_name("verify_visitors.cpp")
        with tempfile.TemporaryDirectory() as tmp:
            exe = Path(tmp) / "visitors"
            flags = ["c++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror"]
            probe = subprocess.run([*flags, "-x", "c++", "-", "-fsyntax-only"],
                                   input="__uint128_t n;", text=True, capture_output=True)
            if probe.returncode:
                self.skipTest("compiler has no unsigned 128-bit integers")
            subprocess.run([*flags, source, "-o", exe], check=True)
            lines = subprocess.check_output([exe], text=True).splitlines()
        rows = {}
        for line in lines:
            x, floor, t, j, z, y = map(int, line.split())
            self.assertIn(floor, (x, 2**71))
            self.assertTrue(0 < z < floor)
            self.assertEqual(trace(x)[0][t], y)
            self.assertEqual(trace(z)[0][j], y)
            rows.setdefault((x, floor), []).append((t, j))
        a, b = 11964567888947214024703, 34109624066557050093567
        c, d = 26645914520182146990079, 37420834612511261065215
        self.assertEqual(rows, {
            (a, a): [(1113, 1), (1115, 0)],
            (a, 2**71): [(1121, 1), (1122, 0)],
            (b, b): [(1116, 1), (1117, 0)],
            (b, 2**71): [(1130, 1), (1131, 0)],
            (c, c): [(97, 94), (739, 1), (740, 0)],
            (c, 2**71): [(842, 3), (988, 1), (989, 0)],
            (d, d): [(1, 19), (1149, 1), (1153, 0)],
            (d, 2**71): [(1175, 0)],
        })


if __name__ == "__main__":
    unittest.main()

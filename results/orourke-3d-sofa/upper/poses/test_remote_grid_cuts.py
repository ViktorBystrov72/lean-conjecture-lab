"""Check the integer section and antichain reductions against direct definitions."""

from itertools import combinations, product
import os
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory
import unittest

import remote_grid as grid
from test_remote_grid import matrix, hamilton


DRIVER = r"""
#define GRID_CUTS_LIBRARY
#include "remote_grid_cuts.cpp"
#include <sstream>

template<int n>
void run(char mode) {
    using G = cuts::Grid<n>;
    using Mask = typename G::Mask;
    if (mode == 'c') {
        int i;
        std::cin >> i;
        for (int a : G::center(i)) std::cout << a << ' ';
    } else if (mode == 'a') {
        cuts::Quaternion q;
        for (int& a : q) std::cin >> a;
        Mask p;
        std::cin >> p;
        typename G::Frame f(q);
        f.fill(q);
        std::cout << f.accepts(p);
    } else if (mode == 'm') {
        cuts::Quaternion q;
        int target;
        std::cin >> target;
        for (int& a : q) std::cin >> a;
        typename G::Frame f(q);
        f.fill(q);
        typename G::Collector out;
        f.enumerate(target, [&](Mask p) { out.add(p); });
        for (auto p : out.finish()) std::cout << p << ' ';
    } else if (mode == 'n') {
        cuts::Quaternion q;
        for (int& a : q) std::cin >> a;
        cuts::Crossing::neighbors(q, [](const auto& p) {
            std::cout << cuts::Crossing::index(p) << ' ';
        });
    } else if (mode == 'r' || mode == 's' || mode == 'w') {
        using C = cuts::Crossing;
        cuts::Quaternion q;
        int upper, forward, target;
        std::cin >> upper >> forward >> target;
        for (int& a : q) std::cin >> a;
        C::Mask p;
        std::cin >> p;
        const C::Pose pose(q, upper);
        C::Lines lines(p);
        if (mode == 'r') {
            const auto support = pose.conflict(lines);
            std::cout << pose.diagonal();
            for (int a : support) std::cout << ' ' << a;
        } else {
            static C search(245, false, false);
            search.target = target;
            search.upper = upper;
            search.increasing = forward;
            if (mode == 's') {
                search.hits.clear();
                search.queue.clear();
                search.resolve(C::index(q), pose, p, lines, p.count()-target);
                for (const auto& a : search.queue) std::cout << a.sites << ' ';
                for (const auto& a : search.hits) std::cout << a << ' ';
            } else {
                if (!pose.diagonal()) throw std::logic_error("not in seed strip");
                for (const auto& a : search.follow(p, {{C::index(q), pose}}))
                    std::cout << a << ' ';
            }
        }
    } else if (mode == 'f') {
        int a, b, c, target, workers;
        std::cin >> a >> b >> c >> target >> workers;
        cuts::Fourth g(target, workers);
        cuts::Fourth::Family x(a), y(b), z(c);
        for (auto& p : x) std::cin >> p;
        for (auto& p : y) std::cin >> p;
        for (auto& p : z) std::cin >> p;
        g.filter(x, z);
        g.filter(y, z);
        cuts::Fourth::Tree check(std::move(z));
        for (auto p : g.join(x, y, {&check}, 4)) std::cout << p << ' ';
    } else if (mode == 'v') {
        int target, jobs;
        std::cin >> target >> jobs;
        cuts::Fourth g(target, jobs);
        std::array<cuts::Fourth::Family, 7> data;
        for (auto& f : data) {
            int size;
            std::cin >> size;
            f.resize(size);
            for (auto& p : f) std::cin >> p;
        }
        std::ostringstream progress;
        auto* normal = std::cout.rdbuf(progress.rdbuf());
        auto res = g.intersect(std::move(data));
        std::cout.rdbuf(normal);
        for (auto p : res) std::cout << p << ' ';
    } else {
        int a, b, target, symmetry;
        std::cin >> a >> b >> target >> symmetry;
        typename G::Family x(a), y(b);
        for (auto& p : x) std::cin >> p;
        for (auto& p : y) std::cin >> p;
        for (auto p : G::combine(x, y, target, symmetry)) std::cout << p << ' ';
    }
    std::cout << '\n';
}

int main() {
    char mode;
    int n;
    while (std::cin >> mode >> n) {
        if (n == 3) run<3>(mode);
        else run<4>(mode);
    }
}
"""


def maximal(masks):
    result = set()
    for v in sorted(masks, key=lambda u: -bin(u).count("1")):
        if not any(v & w == v for w in result):
            result.add(v)
    return result


def direct(n, q, target):
    """Try all triples of actual extremal values. Use no dominance shortcuts."""
    w = (n+2)*sum(a*a for a in q)
    x, y, z = zip(*(grid.rotate(q, p) for p in grid.sites(n)))
    first = (1 << (n*n)) - 1

    def bits(tests):
        return sum(1 << i for i, b in enumerate(tests) if b)

    def enough(p):
        return p & first and bin(p).count("1") >= target

    left = [(bits(t <= a for t in x), bits(a-t <= w for t in x)) for a in set(x)]
    right = [(bits(t >= b for t in y), bits(t-b <= w for t in y)) for b in set(y)]
    slab = [bits(c <= t <= c+w for t in z) for c in set(z)]
    windows = {p for p in slab if enough(p)}
    answers = set()
    for a, r in left:
        if not enough(a):
            continue
        for b, s in right:
            p = a & b & (r | s)
            if enough(p):
                answers.update(p & t for t in windows if enough(p & t))
    return maximal(answers)


def reflect(n, mask, r):
    def index(x, y, z):
        return (x*n+y)*n+z
    return sum(1 << index(x, n-1-y if r & 1 else y, n-1-z if r & 2 else z)
               for x, y, z in grid.sites(n) if mask >> index(x, y, z) & 1)


class SectionTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        source = Path(tmp.name) / "test.cpp"
        cls.program = source.with_suffix("")
        source.write_text(DRIVER)
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O2",
                        "-Wall", "-Wextra", "-Werror", "-pthread",
                        "-I", Path(__file__).resolve().parent,
                        source, "-o", cls.program], check=True)

    def compare(self, lines, expected, radix=2):
        text = subprocess.check_output([self.program], text=True, input="".join(lines))
        rows = text.splitlines()
        self.assertEqual(len(rows), len(expected))
        for row, want, case in zip(rows, expected, lines):
            result = tuple(int(item, radix) for item in row.split())
            if isinstance(want, set):
                self.assertEqual(len(result), len(set(result)))
                result = set(result)
            self.assertEqual(result, want, case[:70])

    def test_centers(self):
        rng = random.Random(3804)
        lines, expected = [], []
        for n in (3, 4):
            m = 80*n
            for f in range(4):
                for j in (0, m**3-1, *(rng.randrange(m**3) for _ in range(40))):
                    lines.append(f"c {n} {f*m**3+j}\n")
                    xyz = [2*(j//m**i % m)+1-m for i in (2, 1, 0)]
                    xyz.insert(f, m)
                    expected.append(tuple(xyz))
        self.compare(lines, expected, 10)

    def test_material_reflections(self):
        # Signed half turns on the two sides of R preserve the lattice.
        rng = random.Random(2012)
        for n in (3, 4):
            m = 80*n
            for _ in range(120):
                q = [rng.randrange(1-m, m, 2) for _ in range(3)]
                q.insert(rng.randrange(4), m)
                base, den = matrix(q)
                for e, h in product((-1, 1), repeat=2):
                    f = (1, e, h)
                    g = (1, 1, e*h)
                    def lift(d):
                        diag = [e*h*t for t in d]
                        return tuple([int(min(diag) == 1)] +
                                     [int(t == 1 and min(diag) == -1) for t in diag])
                    r = grid.canonical(hamilton(lift(g), hamilton(q, lift(f))), m)
                    rows, norm = matrix(r)
                    self.assertEqual(den, norm)
                    for i, j in product(range(3), repeat=2):
                        self.assertEqual(rows[i][j], g[i]*f[j]*base[i][j])

    def test_neighbor_indices(self):
        # Facet changes, sign changes and centers near several edges.
        rng = random.Random(489304)
        m = 320
        queries, answers = [], []

        def index(q):
            i = q.index(m)
            for v in q:
                if v != m:
                    i = i*m + (v+m-1)//2
            return i

        for face in range(4):
            for xyz in product((-319, -317, 317, 319, rng.randrange(-319, 320, 2)), repeat=3):
                q = list(xyz)
                q.insert(face, m)
                for sign in (-1, 1):
                    queries.append("n 4 " + " ".join(str(sign*v) for v in q) + "\n")
                    answers.append({index(r) for r in grid.neighbors(tuple(q), m)} - {index(q)})
        self.compare(queries, answers, 10)

    def test_conflicts(self):
        rng = random.Random(41241)
        space = list(grid.sites(4))
        pts, walk = grid.small_witness(4)
        queries, cases = [], []
        for label, q in walk:
            (x, y, z), den = matrix(q)
            if label:
                x, y, z = y, z, x
            if min(x[0], y[0]) <= 0:
                continue
            seed = (15*abs(z[0]) <= 6*den and 7071*abs(x[0]-y[0]) <= 109*den)
            for selection in (pts, set(rng.sample(space, rng.randrange(1, 385)))):
                mask = sum(1 << i for i, p in enumerate(space) if p in selection)
                queries.append(f"r 4 {label} 0 0 " + " ".join(map(str, q)) + f" {mask:0384b}\n")
                cases.append((seed, selection, label, q))
        output = subprocess.check_output([self.program], text=True, input="".join(queries))
        self.assertEqual(len(output.splitlines()), len(cases))
        self.assertEqual({label for seed, _, label, _ in cases if seed}, {0, 1})
        for (seed, pts, label, q), row in zip(cases, output.splitlines()):
            flag, *triple = map(int, row.split())
            self.assertEqual(seed, flag)
            conflict = {space[i] for i in triple if i >= 0}
            self.assertTrue(conflict <= pts)
            self.assertEqual(not conflict, grid.tests(4, pts, q)[label])
            if conflict:
                self.assertFalse(grid.tests(4, conflict, q)[label])

    def test_splitting_and_walks(self):
        # Enumerate every deletion of at most two sites in small samples.
        # A successful path for the witness must survive on both halves
        # in both labels, even inside a larger candidate mask.
        rng = random.Random(51013)
        space = list(grid.sites(4))
        pts, walk = grid.small_witness(4)
        full = sum(1 << i for i, p in enumerate(space) if p in pts)
        seeds = [[], []]
        for label, q in walk:
            (x, y, z), den = matrix(q)
            if label:
                x, y, z = y, z, x
            if (min(x[0], y[0]) > 0 and 15*abs(z[0]) <= 6*den and
                    7071*abs(x[0]-y[0]) <= 109*den):
                seeds[label].append(q)
        lines, expected = [], []
        for label, forward in product((0, 1), repeat=2):
            q = seeds[label][-forward]
            prefix = f"4 {label} {forward}"
            center = " ".join(map(str, q))
            for _ in range(24):
                sites = [0] + rng.sample(range(16, 384), 9)
                mask = sum(1 << i for i in sites)
                lines.append(f"s {prefix} 8 {center} {mask:0384b}\n")
                legal = set()
                for k in range(3):
                    for dropped in combinations(sites[1:], k):
                        part = [i for i in sites if i not in dropped]
                        if grid.tests(4, [space[i] for i in part], q)[label]:
                            legal.add(sum(1 << i for i in part))
                expected.append(maximal(legal))
            extra = next(i for i in range(384) if not full & (1 << i))
            lines.append(f"w {prefix} 245 {center} {full | (1 << extra):0384b}\n")
            expected.append(None)
        output = subprocess.check_output([self.program], text=True, input="".join(lines))
        self.assertEqual(len(output.splitlines()), len(lines))
        for row, want in zip(output.splitlines(), expected):
            actual = {int(x, 2) for x in row.split()}
            if want is None:
                self.assertTrue(any(p & full == full for p in actual))
            else:
                self.assertEqual(maximal(actual), want)

    def test_frame_maxima(self):
        lines, expected = [], []
        for n, target in ((3, 121), (4, 246)):
            m = 80*n
            for q in ((m, 1, 1, m*2//5+1), (m, 37, -7, m//3+1),
                      (m, 3, -29, m//3+1), (m, m-1, 1, 1),
                      (m, 1, 1, m-1), (m, 1, m-1, 1)):
                lines.append(f"m {n} {target} " + " ".join(map(str, q)) + "\n")
                expected.append(direct(n, q, target))
        self.assertTrue(any(expected))
        self.assertFalse(all(expected))
        self.compare(lines, expected)

    def test_intersection_trees(self):
        rng = random.Random(28016)
        lines, expected = [], []
        for n in (3, 4):
            width = 6*n**3
            for a, b, use in product((0, 13, 38), (9, 35), (0, 1)):
                target = width-14
                def family(k):
                    return [(1 << width)-1 - sum(1 << i for i in rng.sample(
                        range(width), rng.randrange(4, 12))) for _ in range(k)]
                left, right = family(a), family(b)
                lines.append(f"j {n} {a} {b} {target} {use} " +
                             " ".join(f"{m:0{width}b}" for m in left+right) + "\n")
                other = [reflect(n, p, i) for p in right for i in range(4 if use else 1)]
                expected.append(maximal({x & y for x, y in product(left, other)
                                         if bin(x & y).count("1") >= target
                                         and (x & y) & ((1 << (n*n))-1)}))
        self.compare(lines, expected)

    def test_final_acceptance(self):
        rng = random.Random(8990)
        lines, expected = [], []
        for n in (3, 4):
            points, walk = grid.small_witness(n)
            space = list(grid.sites(n))
            m = 80*n

            def check(q, selection):
                mask = sum(1 << i for i, p in enumerate(space) if p in selection)
                lines.append(f"a {n} " + " ".join(map(str, q)) +
                             f" {mask:0{len(space)}b}\n")
                expected.append((int(grid.tests(n, selection, q)[0]),))

            for side, q in walk:
                if not side:
                    check(q, points)
            for _ in range(64):
                q = [rng.randrange(1-m, m, 2) for _ in range(3)]
                q.insert(rng.randrange(4), m)
                for count in (1, 3, len(points), len(space)):
                    check(q, set(rng.sample(space, count)))
        self.assertIn((1,), expected)
        self.assertIn((0,), expected)
        self.compare(lines, expected)

    def test_support_and_grouped_join(self):
        rng = random.Random(182)
        lines, expected = [], []
        width = 384

        def family(size):
            return [(1 << width)-1 - sum(1 << i for i in rng.sample(
                range(width), rng.randrange(3, 10))) for _ in range(size)]

        def orbit(v):
            return {reflect(4, p, sign) for p in v for sign in range(4)}

        for a, b, c in ((0, 8, 5), (3, 10, 0), (14, 31, 26), (41, 32, 3), (35, 36, 1)):
            target = width-13
            x, y, z = family(a), family(b), family(c)
            masks = " ".join(f"{m:0384b}" for m in x+y+z)
            lines.append(f"f 4 {a} {b} {c} {target} 3 {masks}\n")
            future = orbit(z)

            def good(p):
                return any(bin(p & h).count("1") >= target for h in future)

            x = list(filter(good, x))
            y = list(filter(good, y))
            if len(x) > len(y):
                x, y = y, x
            expected.append(maximal({p & q for p, q in product(orbit(x), y)
                                     if good(p & q)}))
        self.compare(lines, expected)

    def test_seven_cuts_up_to_reflections(self):
        rng = random.Random(436)
        lines, expected = [], []
        width = 384

        def orbit(v):
            return {reflect(4, p, sign) for p in v for sign in range(4)}

        for target, workers in product((370, 374, 377), (1, 3)):
            families = []
            for _ in range(7):
                family = []
                for _ in range(3):
                    missing = rng.sample(range(16, 32), 5)
                    family.append((1 << width)-1 - sum(1 << i for i in missing))
                families.append(family)
            # Include a copy of a sparse transverse pattern in every cut.
            common = (1 << width)-1 - sum(1 << i for i in range(8))
            for family in families:
                family.append(reflect(4, common, rng.randrange(4)))
            masks = " ".join(str(len(v))+" "+" ".join(f"{p:0384b}" for p in v)
                             for v in families)
            lines.append(f"v 4 {target} {workers} {masks}\n")
            current = maximal(families[0])
            for v in families[1:]:
                current = maximal({p & q for p, q in product(current, orbit(v))
                                   if bin(p & q).count("1") >= target})
            expected.append(maximal(orbit(current)))

        text = subprocess.check_output([self.program], text=True, input="".join(lines))
        rows = text.splitlines()
        self.assertEqual(len(rows), len(expected))
        for row, want in zip(rows, expected):
            result = {int(p, 2) for p in row.split()}
            self.assertEqual(maximal(orbit(result)), want)


if __name__ == "__main__":
    unittest.main()

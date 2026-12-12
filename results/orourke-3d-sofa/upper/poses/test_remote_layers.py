"""Exact third checks of the finite arithmetic in REMOTE_LAYERS.md.

The main certificate exhausts boxes. These tests separately exercise
line intersections, the midpoint integral bound, the span comparison,
and the two centered and translated slab inequalities on rational examples.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
import os
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory
import unittest

S = 10**6
C = 1414214
DRIVER = r"""
#define REMOTE_LAYERS_LIBRARY
#include "remote_layers.cpp"
using namespace remote;

void polygon() {
    int n;
    std::cin>>n;
    Polygon p;
    while (n-->0) {
        I a,b,c;
        std::cin>>a>>b>>c;
        p.cut(a,b,c);
    }
    alternate=false;
    std::cout<<p.area()<<' '<<p.edgeArea()<<'\n';
}

void enclose() {
    I r,s,p,q,t;
    std::cin>>r>>s>>p>>q>>t;
    const auto v=unit({r,s});
    const I k=projection(q), kap=projection(p);
    std::cout<<v.x.lo<<' '<<v.x.hi<<' '<<v.y.lo<<' '<<v.y.hi<<' '
             <<k<<' '<<kap<<' '<<spanWidth(t,k,kap)<<'\n';
}

void print(const Polygon& p) {
    std::cout<<p.count;
    for (int i=0;i<p.count;++i) {
        const auto a=p.lines[i];
        std::cout<<' '<<a.x<<' '<<a.y<<' '<<a.c;
    }
    std::cout<<'\n';
}

void slab() {
    I r,p,s,q,t;
    int j;
    std::cin>>r>>p>>s>>q>>t>>j;
    const Marker m({r,r+1},{p,p+1});
    const Slab second(m,unit({s,s+1},j),{q,q+1});
    Layer layer{t,t,{},{}};
    Slab(m).add(layer,m,t>=m.limit,true);
    second.add(layer,m,t>=m.limit,true);
    print(layer.left);
}

int main() {
    char tag;
    while (std::cin>>tag) {
        switch (tag) {
        case 'p': polygon(); break;
        case 'e': enclose(); break;
        case 's': slab(); break;
        default: return 2;
        }
    }
}
"""


def rows(exe, requests):
    out = subprocess.run([exe], input="\n".join(requests) + "\n", text=True,
                         capture_output=True, check=True)
    lines = out.stdout.splitlines()
    if len(lines) != len(requests):
        raise ValueError(out.stderr)
    return [list(map(int, line.split())) for line in lines]


def dot(v, w):
    return sum(a*b for a, b in zip(v, w))


def cross(o, a, b):
    return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])


def reference_area(cuts):
    """Enumerate rational pair intersections and take a monotone hull."""
    planes = list(cuts) + [(1, 0, 1), (-1, 0, 1), (0, 1, 1), (0, -1, 1)]
    pts = set()
    for (a, b, c), (d, e, f) in combinations(planes, 2):
        det = a*e-b*d
        if not det:
            continue
        x, y = c*e-b*f, a*f-c*d
        if det < 0:
            det, x, y = -det, -x, -y
        if all(r*x+s*y <= t*det for r, s, t in planes):
            pts.add((F(x, det), F(y, det)))
    if len(pts) < 3:
        return F(0)

    def half(order):
        h = []
        for v in order:
            while len(h) >= 2 and cross(h[-2], h[-1], v) <= 0:
                h.pop()
            h.append(v)
        return h[:-1]

    hull = half(sorted(pts)) + half(sorted(pts, reverse=True))
    return sum(cross((0, 0), a, b) for a, b in zip(hull, hull[1:]+hull[:1])) / 8


def circle(t):
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def quarter(v, count):
    x, y = v
    for _ in range(count):
        x, y = -y, x
    return x, y


def clipped_length(a, bands):
    """Accumulate the actual lengths left on two rational end intervals."""
    g = max(F(0), a-F(1414213, S))
    value = F(0)
    for x, y in ((-a, -g), (g, a)):
        for w, at, slope in bands:
            if not slope:
                if abs(at) > w:
                    x = y+1
                    break
            else:
                x = max(x, (-w-at)/slope)
                y = min(y, (w-at)/slope)
        value += max(F(0), y-x)
    return value


class LayerChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = TemporaryDirectory()
        src = Path(cls.tmp.name) / "drive.cpp"
        cls.exe = Path(cls.tmp.name) / "check"
        src.write_text(DRIVER)
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O2",
                        "-I", Path(__file__).resolve().parent, src, "-o", cls.exe],
                       check=True)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_two_area_kernels(self):
        rng = random.Random(992273)
        examples = [
            [], [(0, 0, -1)], [(1, 1, 0)]*20,
            [(1, 2, 1), (-2, -4, -2)], [(1, 2, 1), (-2, -4, -3)],
            [(1, 0, -1), (0, 1, -1)], [(1, 0, -1), (0, 1, 0)],
            [(999999, 1000000, 999999), (1000000, 1000001, 1000000)],
            [(-8*S, 4*S, -5*S), (4*S, -2*S, 3*S)],
        ]
        for _ in range(2000):
            def coeff():
                return rng.randint(-2*S, 2*S)
            cuts = []
            for _ in range(rng.randint(1, 18)):
                a, b = coeff(), coeff()
                c = rng.randint(-250000, 1800000)
                cuts.append((a, b, c))
            if rng.randrange(2):
                cuts.append(tuple(2*x for x in cuts[0]))
            examples.append(cuts)
        queries = ["p " + str(len(planes)) + " " +
                   " ".join(str(x) for row in planes for x in row)
                   for planes in examples]
        for planes, answers in zip(examples, rows(self.exe, queries)):
            truth = S*reference_area(planes)
            for answer in answers:
                self.assertLessEqual(truth, answer, planes)
                self.assertLessEqual(answer, truth+len(planes)+4, planes)

    def test_span_and_unit_vectors(self):
        rng = random.Random(8813)
        cases = []
        for _ in range(4000):
            r = rng.randint(-S, S)
            s = rng.randint(r, S)
            q = rng.randint(0, 300000)
            p = rng.randint(0, q)
            k = isqrt(S*S-q*q)
            t = rng.randint((2110000*S+k-1)//k, (2*C*S)//k)
            cases.append((r, s, p, q, t))
        queries = ["e " + " ".join(map(str, row)) for row in cases]
        for (r, s, p, q, t), out in zip(cases, rows(self.exe, queries)):
            xl, xh, yl, yh, k, kap, width = out
            self.assertEqual(k, isqrt(S*S-q*q))
            self.assertEqual(kap, isqrt(S*S-p*p))
            for a in (r, s, (s+r)//2, min(s, max(0, r))):
                den = S*S+a*a
                self.assertLessEqual(xl*xl*den, S**4)
                self.assertGreaterEqual(xh*xh*den, S**4)
                # Check lower and upper bounds including negative sine.
                for sign, z in ((1, yl), (-1, yh)):
                    value, numerator = sign*z, sign*a*S
                    if value > 0:
                        self.assertGreater(numerator, 0)
                        self.assertLessEqual(value*value*den, numerator*numerator)
                    elif numerator < 0:
                        self.assertGreaterEqual(value*value*den, numerator*numerator)
            # W-C+3*kap*t/4 >= (kap*t/4)/sqrt((kt/2)^2-1).
            m = F(k*t, 2*S*S)
            a = F(kap*t, 4*S*S)
            lhs = F(width-C, S) + 3*a
            self.assertGreater(lhs, 0)
            self.assertGreaterEqual(lhs*lhs*(m*m-1), a*a)

    def test_sections(self):
        rng = random.Random(5523)
        inputs = []
        zs = []
        high = 0
        for _ in range(1800):
            h = circle(F(rng.randrange(-400, 401), 1000))
            v = quarter(h, 1)
            n0 = circle(F(rng.randrange(-400, 401), 1000))
            j = rng.randrange(4)
            n = quarter(n0, j)
            kap, p = circle(F(rng.randrange(0, 201), 1000))
            lam, q = circle(F(rng.randrange(0, 201), 1000))
            d = F(rng.randint(130, 210), 100)
            b1, b2 = (F(rng.randint(-12, 12), 100) for _ in range(2))
            pts = [tuple(F(rng.randint(-50, 50), 100) for _ in range(2)) for _ in range(2)]

            def length(w):
                y = dot(v, w)
                bands = [(kap/2, y-b1, p),
                         (F(1, 2), lam*dot(n, w) + p*q*y/kap-b2, q/kap)]
                return clipped_length(d+dot(h, w), bands)/kap
            t = min(int(S*length(w)) for w in pts)-1
            if t <= 0:
                continue
            high += int(kap*t > C)
            z2 = tuple(x-y for x, y in zip(*pts))
            zs.append(z2)
            inputs.append(f"s {int(S*h[1]//h[0])} {int(S*p)} "
                          f"{int(S*n0[1]//n0[0])} {int(S*q)} {t} {j}")
        self.assertGreater(high, 500)
        self.assertGreater(len(inputs)-high, 150)
        for (x, y), values in zip(zs, rows(self.exe, inputs)):
            self.assertEqual(len(values), 1 + 3*values[0])
            for a, b, c in zip(values[1::3], values[2::3], values[3::3]):
                self.assertLessEqual(a*x+b*y, c)

    def test_midpoint_majorant(self):
        # xy <= M^2 from the Minkowski mean, including a vanished endpoint.
        for x, y in product(range(101), repeat=2):
            L = max(1, x, y)
            M = isqrt(x*y)
            if M*M < x*y:
                M += 1
            self.assertLessEqual(L*(x+y), L*L + M*M)


if __name__ == "__main__":
    unittest.main()

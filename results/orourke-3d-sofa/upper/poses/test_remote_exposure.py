"""Rational checks of the angle cover and the bounds for long sections."""
from fractions import Fraction as F
from itertools import product
from math import isqrt
import os
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory
import unittest

if __package__:
    from .test_remote_layers import C, S, circle, quarter, rows
else:
    from test_remote_layers import C, S, circle, quarter, rows


DRIVER = r"""
#define REMOTE_EXPOSURE_LIBRARY
#include "remote_exposure.cpp"
using namespace exposure;

void table() {
    std::cout<<firstPitch<<' '<<lowPitch<<' '<<widePitch<<' '
             <<turn<<' '<<offsetBound<<' '<<yawFloor;
    for (const auto& v: tests)
        std::cout<<' '<<v.first<<' '<<v.last<<' '<<v.extra<<' '<<v.factor
                 <<' '<<v.usePitch<<' '<<v.tightOffset<<' '<<v.wide;
    std::cout<<'\n';
}

void opposite() {
    Rule r;
    I a;
    std::cin>>r.quadrant>>r.swap>>r.sign>>r.extra>>a;
    const Vec v=oppositeRay(r,point(a));
    std::cout<<v.x.lo<<' '<<v.x.hi<<' '<<v.y.lo<<' '<<v.y.hi<<'\n';
}

void endValues() {
    I p,P,q,Q,k,t;
    std::cin>>p>>P>>q>>Q>>k>>t;
    const Marker m(point(0),{p,P});
    const Exposure e{1311000,true,{q,Q}};
    std::cout<<opening(t,k)<<' '<<e.width(m,t)<<' '<<e.value(m,k,t)
             <<' '<<stripWidth(m,{q,Q},t)<<'\n';
}

int main() {
    char tag;
    while (std::cin>>tag) {
        switch(tag) {
        case 'T': table(); break;
        case 'O': opposite(); break;
        case 'V': endValues(); break;
        default: return 2;
        }
    }
}
"""


def squared_secant(r, s):
    """sec^2(arctan(r) + arctan(s)) in the positive cosine region."""
    assert r*s < 1
    return (1+r*r)*(1+s*s)/(1-r*s)**2


def request(tag, *args):
    return tag + " " + " ".join(map(str, args))


class ExposureChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = TemporaryDirectory()
        src = Path(cls.tmp.name) / "drive.cpp"
        cls.exe = Path(cls.tmp.name) / "check"
        src.write_text(DRIVER)
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O2",
                        "-Wall", "-Wextra", "-Werror",
                        "-I", Path(__file__).resolve().parent, src, "-o", cls.exe],
                       check=True)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_angle_cover(self):
        table, = rows(self.exe, ["T"])
        self.assertEqual(table[:6], [445000, 190000, 180000, 600000, 1850000, 2040000])
        self.assertEqual(len(table), 6 + 7*13)
        trials = [table[i:i+7] for i in range(6, len(table), 7)]
        # Each projection, its second ray and the other hypotheses apply
        # throughout the stated range. Check both ends and all transitions.
        r04, r06 = F(2, 5), F(3, 5)
        r012, r021, r053 = F(3, 25), F(21, 100), F(53, 100)
        mid = [r012, F(13, 50), r06, F(1)]
        tail = [F(x, 1000) for x in (0, 25, 50, 80, 120, 160, 210)]
        self.assertEqual(tail[-1], r021)
        rays = [r06, r04, r04, r04, r04, r06, r053] + [F(1)]*6
        extras = [0, 0] + mid[:-1] + [0, r012] + tail[:-1]
        for i, (a, b, extra, factor, use, offset, sweep) in enumerate(trials, 1):
            f, e = F(factor, S), rays[i-1]
            self.assertEqual(F(a, S), e)
            self.assertEqual(b, S if i == 1 else a)
            self.assertEqual(F(extra, S), extras[i-1])
            self.assertEqual((use, offset, sweep), (i == 2 or i >= 6, i >= 6, i >= 8))
            if i == 1:
                self.assertGreaterEqual(f*f, 1+r04*r04)
            elif i in (2, 6, 7):
                u = r021 if i == 7 else r012
                v = F(1) if i == 2 else 1/r04
                self.assertLessEqual(e, r04 if i == 2 else 1)
                self.assertGreaterEqual(f*f, squared_secant(e, u))
                self.assertGreaterEqual(f*f, squared_secant(v, -e))
            elif i < 6:
                # cos(D+u) >= 2/F^2-1, both sides compared by sign first.
                u = mid[i-2]
                threshold = 2/(f*f) - 1
                self.assertLessEqual(u, 1)
                self.assertLessEqual(max(threshold, 0)**2 * 2*(1+u*u), (1-u)**2)
            else:
                self.assertGreaterEqual(f*f, squared_secant(1, tail[i-7]))

    def test_relative_signs(self):
        # Compare each sign and quarter turn against explicit planar
        # vectors, including both possible references for a diagonal.
        tests = []
        for j, sign in product(range(4), (-1, 1)):
            for x in (25000, 50000, 80000, 120000, 160000, 210000, 260000, 600000):
                for slope in (-530000, -400000, 400000, 530000, S):
                    tests.append((j, 0, sign, x, slope))
                tests.append((j, 1, sign, x, S))
        queries = [request("O", *t) for t in tests]
        for (j, swap, sign, x, a), out in zip(tests, rows(self.exe, queries)):
            w = (-x, S) if swap else (S, x if a < 0 else -x)
            dx, dy = quarter(w, j)
            for v, lo, hi in zip((dx, dy), out[::2], out[1::2]):
                # lo <= v*S*sign/sqrt(S^2+x^2) <= hi
                for z, n in ((lo, v*S*sign), (-hi, -v*S*sign)):
                    if z > 0:
                        self.assertGreater(n, 0)
                        self.assertLessEqual(z*z*(S*S+x*x), n*n)
                    elif n < 0:
                        self.assertGreaterEqual(z*z*(S*S+x*x), n*n)

    def check_opening(self, m, bound):
        """Verify bound >= max(0, (1 - sqrt(m^2 - 1))/m)."""
        self.assertGreaterEqual(bound, 0)
        self.assertGreaterEqual(m*m-1, max(0, 1-m*bound)**2)

    def test_endpoint_and_chord_bounds(self):
        rng = random.Random(60492)
        samples, queries = [], []
        for i in range(2400):
            limit = 180000 if i % 2 == 0 else 190000
            k = isqrt(S*S-limit*limit)
            low = (2040000*S+k-1)//k
            last = 2*((C*S+k-1)//k)
            # Stereographic parameters give rational p, q, kappa and lambda.
            def angle():
                u = rng.randint(0, 9000 if limit == 180000 else 9580)
                return circle(F(u if i > 1 else 0, 100000))

            def box(q):
                value = int(S*q)
                d = rng.choice([0, 1, 100, 10000, 50000])
                return max(0, value-d), min(limit, value+1+d)
            kap, p = angle()
            lam, q = angle()
            p0, p1 = box(p)
            q0, q1 = box(q)
            self.assertTrue(p0 <= S*p <= p1 and q0 <= S*q <= q1)
            t0 = low if i % 6 == 0 else rng.randint(low, last-1)
            t1 = last if i % 5 == 0 else rng.randint(t0+1, last)
            for t in (t0, t1):
                queries.append(request("V", p0, p1, q0, q1, k, t))
            samples.append((kap, p, lam, q, k, t0, t1))
        results = iter(rows(self.exe, queries))
        c = F(C, S)
        for kap, p, lam, q, k, t0, t1 in samples:
            def exact(t):
                gap = c-kap*t
                b = kap+2*p*gap
                return (1+q*(2*gap+p*b)/kap)/lam

            left, right = next(results), next(results)
            for ti, data in ((t0, left), (t1, right)):
                t = F(ti, S)
                m = k*t/(2*S)
                opening, width, val, strip = (F(a, S) for a in data)
                self.check_opening(m, opening)
                self.assertLessEqual(width, 1)
                self.assertGreaterEqual(width, exact(t))
                self.assertGreaterEqual(strip, (1+q*((2*c+p)/kap-2*t))/lam)
                self.assertGreaterEqual(val, opening*width*F(1311, 1000))
            for r in (F(1, 7), F(1, 2), F(5, 6)):
                t = ((1-r)*t0+r*t1)/S
                value = ((1-r)*left[2]+r*right[2])/S
                scale = exact(t)*F(1311, 1000)
                self.assertGreater(scale, 0)
                self.check_opening(k*t/(2*S), value/scale)


if __name__ == "__main__":
    unittest.main()

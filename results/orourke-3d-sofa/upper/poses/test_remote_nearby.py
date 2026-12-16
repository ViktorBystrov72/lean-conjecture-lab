"""Independent rational comparisons for the two half turns in NEARBY.md."""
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
    from .test_remote_exposure import S, rows, sqrt_bounds
else:
    from test_remote_exposure import S, rows, sqrt_bounds


DRIVER = r"""
#define NEARBY_LIBRARY
#include "remote_nearby.cpp"

int main() {
    using namespace nearby;
    I r,cap,t;
    while (std::cin>>r>>cap>>t) {
        if (r<0) {
            std::cout<<trial<<' '<<divider<<' '<<pitch<<' '<<ratio;
            for (I x : ends) std::cout<<' '<<x;
            std::cout<<'\n';
            continue;
        }
        const I k=projection(cap);
        const Reach f(r,cap);
        std::cout<<k<<' '<<exposure::yawStart(k)<<' '
                 <<f.sec<<' '<<f.skew<<' '<<f.width(t,k)<<'\n';
    }
}
"""


class HalfTurnChecks(unittest.TestCase):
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
        data, = rows(cls.exe, ["-1 0 0"])
        cls.trial, cls.pivot, cls.pitch, cls.ratio, *cls.ends = data

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_ranges(self):
        self.assertEqual((self.trial, self.pivot, self.pitch, self.ratio),
                         (2300000, 85000, 150000, 970000))
        self.assertEqual(self.ends, [0, 250000, 400000, 520000, 650000,
                                     790000, 900000, 970000])
        self.assertLess(self.pitch*self.ratio, S*S)
        self.assertGreater(self.trial*435000, S*S)
        self.assertLess(3*435000**2, S*S)
        self.assertLess(2*S**4, self.trial**2*(S*S-435000**2))

    def test_two_contributions(self):
        """Use rational root enclosures independent of C++ fixed-point rounding."""
        rng = random.Random(902764)
        inputs = []
        for r, p in product(self.ends, [0, self.pivot, self.pitch]):
            inputs.extend([(r, p)]*5)
        inputs.extend((rng.randint(0, self.ratio), rng.randint(0, self.pitch))
                      for _ in range(2800))
        queries = []
        for i, (r, p) in enumerate(inputs):
            k = isqrt(S*S-p*p)
            low = 2*S*S//isqrt(2*k*k-S*S)+1
            last = isqrt(8*S**4//(k*k))
            t = [low, low+1, last, last+1, rng.randint(low, last+20)][i % 5]
            queries.append(f"{r} {p} {t}")
        c = sqrt_bounds(F(2))[1]
        cases = [0, 0]
        for request, reply in zip(queries, rows(self.exe, queries)):
            r, p, t = (F(int(x), S) for x in request.split())
            k, start, sec, skew, bound = (F(x, S) for x in reply)
            self.assertLessEqual(k*k+p*p, 1)
            self.assertGreater((2*k*k-1)*start**2, 4)
            self.assertGreaterEqual(t, start)
            m = t*k/2
            self.assertGreater(m, 1)
            factor = sqrt_bounds(1+r*r)[1]
            self.assertGreaterEqual(sec, factor)
            self.assertGreaterEqual(skew*(1-r*p), sec)
            root = sqrt_bounds(m*m-1)[0]
            turn = factor*max(0, 1-root)/m
            mixed = factor*max(0, c-m)/(1-r*p)
            cases[mixed > turn] += 1
            self.assertGreaterEqual(bound, max(turn, mixed))
        self.assertTrue(all(cases))

    def test_signs_and_different_pitches(self):
        """Check the mixed span slope with the two independent signs and slopes."""
        rng = random.Random(411709)
        for _ in range(800):
            # Stereographic parameters give rational unit directions.
            rays = []
            for _ in range(2):
                a = F(rng.randint(-400, 400), 1000)
                b = F(rng.randint(0, 75), 1000)
                rays.append(((1-a*a)/(1+a*a), 2*a/(1+a*a),
                             (1-b*b)/(1+b*b), 2*b/(1+b*b)))
            r = max(abs(y)/x for x, y, _, _ in rays)
            cap = max(p for _, _, _, p in rays)
            self.assertLessEqual(r, F(self.ratio, S))
            self.assertLessEqual(cap, F(self.pitch, S))
            base = sum(1/k for _, _, k, _ in rays)
            for signs in product([-1, 1], repeat=2):
                slope = sum((x+sign*p*y)/k for sign, (x, y, k, p) in zip(signs, rays))
                self.assertGreater(slope, 0)
                self.assertGreaterEqual((1+r*r)*slope**2, (1-r*cap)**2*base**2)


if __name__ == "__main__":
    unittest.main()

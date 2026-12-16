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
    from .test_remote_layers import C, S, circle, dot, quarter, reference_area, rows
else:
    from test_remote_layers import C, S, circle, dot, quarter, reference_area, rows


DRIVER = r"""
#define REMOTE_EXPOSURE_LIBRARY
#include "remote_exposure.cpp"
using namespace exposure;

void table() {
    std::cout<<trialVolume<<' '<<firstPitch<<' '<<lowPitch<<' '
             <<turn<<' '<<adverse<<' '<<narrowRatio<<' '<<crossFactor;
    for (const auto& v: tests)
        std::cout<<' '<<v.first<<' '<<v.last<<' '<<v.extra<<' '<<v.factor
                 <<' '<<v.axisSlope<<' '<<v.diagonal<<' '<<v.wide<<' '<<v.pivot;
    std::cout<<'\n';
}

void directions() {
    Rule r;
    int i;
    std::cin>>i>>r.chart>>r.side>>r.sign;
    r.job=tests[i];
    const auto s=r.firstSlope();
    std::cout<<s.lo<<' '<<s.hi;
    for (auto v : {r.oppositeRay(),r.diagonal(),r.axis()})
        std::cout<<' '<<v.x.lo<<' '<<v.x.hi<<' '<<v.y.lo<<' '<<v.y.hi;
    std::cout<<'\n';
}

void band() {
    Interval p;
    I k,t,f;
    Vec axis;
    std::cin>>p.lo>>p.hi>>k>>t>>f>>axis.x.lo>>axis.x.hi>>axis.y.lo>>axis.y.hi;
    const Marker m(point(0),p);
    const Band b({f,false,{},axis},m);
    std::cout<<b.gain<<' '<<b.slope<<' '<<b.cap(m,t,k)
             <<' '<<openingLow(t,k)<<'\n';
}

void control(bool paired, bool raw) {
    Interval r,p,q,s;
    int j;
    bool high,tight,both;
    I l,u,d;
    std::cin>>r.lo>>r.hi>>p.lo>>p.hi>>q.lo>>q.hi>>s.lo>>s.hi
            >>j>>high>>tight>>both>>l>>u>>d;
    const Marker m(r,p);
    Layer layer{l,u,{},{},paired};
    if (raw) {
        Slab(m).add(layer,m,high,tight,d);
        Slab(m,unit(s,j),q).add(layer,m,high,tight,d);
    } else {
        own.add(layer,m,high,tight,d);
        Control{unit(s,j),q,both ? Control::eitherSign : Control::oriented}
            .add(layer,m,high,tight,d);
    }
    for (const Polygon* poly : {&layer.left,&layer.middle}) {
        std::cout<<poly->count<<' ';
        for (int i=0;i<poly->count;++i) {
            const Line a=poly->lines[i];
            std::cout<<a.x<<' '<<a.y<<' '<<a.c<<' ';
        }
    }
    std::cout<<'\n';
}

void endValues() {
    I p,P,q,Q,k,t;
    std::cin>>p>>P>>q>>Q>>k>>t;
    const Marker m(point(0),{p,P});
    const Exposure e{1311000,true,{q,Q},{}};
    const I cap=mulUp(mulUp(opening(t,k),e.factor),e.width(m,t));
    std::cout<<opening(t,k)<<' '<<e.width(m,t)<<' '<<cap
             <<' '<<stripWidth(m,{q,Q},t)<<' '<<yawStart(k)<<'\n';
}

void truncate() {
    int n;
    Vec e;
    I l,r;
    std::cin>>e.x.lo>>e.x.hi>>e.y.lo>>e.y.hi>>l>>r>>n;
    Layer layer{0,1,{},{}};
    while (n-->0) {
        I a,b,c,d;
        std::cin>>a>>b>>c>>d;
        layer.strip({point(a),point(b)},c,d);
    }
    for (bool alt : {false,true}) {
        alternate=alt;
        std::cout<<truncatedArea(layer.left,e,l)<<' '
                 <<truncatedIntegral(layer,e,l,r)<<' ';
    }
    std::cout<<'\n';
}

int main() {
    char tag;
    while (std::cin>>tag) {
        switch(tag) {
        case 'T': table(); break;
        case 'O': directions(); break;
        case 'B': band(); break;
        case 'S': control(false,false); break;
        case 'P': control(true,false); break;
        case 'R': control(true,true); break;
        case 'A': {
            I l, m;
            std::cin>>l>>m;
            std::cout<<pairCap(l,std::min(l,m))<<'\n';
            break;
        }
        case 'V': endValues(); break;
        case 'C': truncate(); break;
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


def cut_area(strips, e, length, u):
    """Intersect both translated polygons by listing their actual halfplanes."""
    planes = []
    for a, b, c, d in strips:
        for sign in (-1, 1):
            planes.append((sign*a, sign*b, c+(d-c)*u))
    outer = reference_area(planes)
    shifted = []
    for a, b, c in planes + [(S, 0, S), (-S, 0, S), (0, S, S), (0, -S, S)]:
        delta = (a*e[0]+b*e[1])*length/S
        for sign in (-1, 1):
            shifted.append((a, b, c+sign*delta))
    return outer-reference_area(shifted)


def enclosure(x, pad=0):
    return (x*S)//1-pad, -((-x*S)//1)+pad


def sqrt_bounds(x):
    scale = 10**18
    n = isqrt((x*scale*scale)//1)
    return F(n, scale), F(n+1, scale)


def band_reference(kap, p, k, t, f, cos, sin):
    """Bound the exact band expression from above by rational arithmetic."""
    m = k*t/2
    r, r_hi = sqrt_bounds(m*m-1)
    c = sqrt_bounds(F(2))[1]
    w = c + kap*t*(1/r-3)/4
    a = max(0, (1-r)/m)
    d = max(0, w-max(0, (1-r_hi)/m))
    b = kap+2*p*(c-kap*t)
    u, u_hi = sqrt_bounds(f*f-1)
    gain = 2*u_hi/(1+f*cos)
    slope = max(0, (u_hi*sin-cos)/(sin+u*cos))
    return gain, slope, a*b+d*(gain*a+slope*d)


def exact_vertices(h, n, kap, p, lam, q, high, d, t, paired=False):
    """Clip the original strips, keeping the sign of the mixed difference."""
    poly = list(quarter((F(1), F(1)), i) for i in range(4))
    v = quarter(h, 1)
    second = tuple(lam*x+q*p*y/kap for x, y in zip(n, v))
    rad = F(1414213, S) if high else d+sum(map(abs, h))/2
    signs = [(-1, -1), (1, 1)] if high else list(product((-1, 1), repeat=2))
    if paired:
        signs = [(-1, -1)]
    for normal, gamma, base in ((v, p, kap), (second, q/kap, F(1))):
        rhs = base if paired else base+2*gamma*(rad-kap*t)
        for sign, (sx, sy) in product((-1, 1), signs):
            if not poly:
                return []
            a = sign*normal[0]+sx*gamma*h[0]
            b = sign*normal[1]+sy*gamma*h[1]
            new = []
            prev = poly[-1]
            old = dot((a, b), prev)-rhs
            for point in poly:
                cur = dot((a, b), point)-rhs
                if (old < 0 < cur) or (cur < 0 < old):
                    new.append(tuple((cur*x-old*y)/(cur-old) for x, y in zip(prev, point)))
                if cur <= 0:
                    new.append(point)
                prev, old = point, cur
            poly = new
    return poly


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

    def trials(self):
        table, = rows(self.exe, ["T"])
        self.assertEqual(table[:7], [2190000, 460000, 240000, 900000,
                                     540000, 360000, 1063000])
        self.assertEqual(len(table), 7 + 8*19)
        return [table[i:i+8] for i in range(7, len(table), 8)]

    def test_angle_cover(self):
        r04, r055, r06 = F(2, 5), F(11, 20), F(3, 5)
        r012, r054, r036, r09 = F(3, 25), F(27, 50), F(9, 25), F(9, 10)
        mid = [r012, F(13, 50), r06, F(1)]
        tail = [F(x, 1000) for x in (0, 20, 50, 90, 140, 200, 275, 360, 450, 540)]
        self.assertEqual(tail[-1], r054)
        rays = [r09, r036, r036, r04, r055, r04, r04, r04, r06, r06] + [F(1)]*9
        extras = [0, 0, r012, 0, 0] + mid[:-1] + [0, r012] + tail[:-1]
        for i, (a, b, extra, factor, axis, diagonal, sweep, pivot) in enumerate(self.trials(), 1):
            f, e = F(factor, S), F(axis, S)
            self.assertTrue(0 < pivot < 240000)
            self.assertEqual(F(a, S), rays[i-1])
            self.assertEqual(b, S if i == 1 else a)
            self.assertEqual(F(extra, S), extras[i-1])
            self.assertEqual((axis == a, diagonal, sweep), (i == 9 or i >= 11, i >= 9, i >= 11))
            if i == 1:
                self.assertEqual(axis, 0)
                self.assertGreaterEqual(f*f, 1+r036*r036)
            elif i <= 10:
                u = ([r012, r04, r012, r012] + mid[1:] + [r012, r054])[i-2]
                v = ([r04, r04, r055] + [F(1)]*4 + [1/r04]*2)[i-2]
                self.assertTrue(0 <= e <= rays[i-1])
                self.assertGreaterEqual(f*f, squared_secant(e, u))
                self.assertGreaterEqual(f*f, squared_secant(v, -e))
            else:
                self.assertGreaterEqual(f*f, squared_secant(1, tail[i-10]))

    def test_geometric_margins(self):
        # A rational upper bound for sqrt(2) and a lower bound for k.
        c, p, k, turn = F(C, S), F(6, 25), F(97, 100), F(9, 10)
        self.assertGreater(c*c, 2)
        self.assertLess(k*k, 1-p*p)
        self.assertLess(p*p/(1-p*p), (1-turn**2)/(1+turn**2))
        self.assertLess(F(1, 2)+(1+p*p/k)*c/2+2*p*c/k, 2)
        self.assertLess(2*(c/k+F(1, S)), F(292, 100))
        self.assertGreater(k+2*p*(F(1414213, S)-F(292, 100)), 0)
        self.assertGreater(1+p*(2*F(1414213, S)-2*F(292, 100)), 0)
        self.assertGreater(2*F(1914, 1000), 2*(c/k+F(1, S))+p*c)

    def test_bands(self):
        rng = random.Random(81235)
        samples, queries = [], []
        factors = [a[3] for a in self.trials()]
        for i in range(1200):
            f = rng.choice(factors)
            # The marked direction is horizontal. Choose a rational
            # relative rotation satisfying the specified secant bound.
            while True:
                x, y = circle(F(rng.randint(0, 750), 1000))
                if x*f >= S:
                    break
            axis = quarter((x, y), 2*(i % 2))
            pad = rng.choice([0, 1, 200, 5000])
            box = [z for a in axis for z in enclosure(a, pad)]
            kap, p = circle(F(rng.randint(0, 121), 1000))
            p0, p1 = enclosure(p, pad)
            p0, p1 = max(0, p0), min(240000, p1)
            self.assertTrue(p0 <= S*p <= p1)
            k = isqrt(S*S-rng.randint(p1, 240000)**2)
            start = (2110000*S+k-1)//k
            last = 2*((C*S+k-1)//k)
            t0 = start if i % 6 == 0 else rng.randint(start, last-1)
            t1 = last if i % 5 == 0 else rng.randint(t0+1, last)
            for t in (t0, t1):
                queries.append(request("B", p0, p1, k, t, f, *box))
            samples.append((kap, p, F(k, S), F(t0, S), F(t1, S), F(f, S), x, y))
        results = iter(rows(self.exe, queries))
        for kap, p, k, t0, t1, f, x, y in samples:
            left, right = next(results), next(results)
            for t, data in ((t0, left), (t1, right)):
                m = k*t/2
                lower = F(data[3], S)
                if lower > 0:
                    self.assertLessEqual(lower*m, 1)
                    self.assertGreaterEqual((1-lower*m)**2, m*m-1)
                for value, truth in zip(data, band_reference(kap, p, k, t, f, x, y)):
                    self.assertGreaterEqual(F(value, S), truth)
            for r in (F(1, 7), F(1, 2), F(5, 6)):
                t = (1-r)*t0+r*t1
                value = ((1-r)*left[2]+r*right[2])/S
                self.assertGreaterEqual(value, band_reference(kap, p, k, t, f, x, y)[2])

    def test_mean_area(self):
        # Include empty slices, the transition at 4M = L and odd half-units.
        rng = random.Random(27924)
        pairs = list(product([0, 1, 2, 3, 4, 5, S-1, S],
                             [0, 1, 2, S//4-1, S//4, S//4+1, S, S+1]))
        pairs += [(rng.randrange(S+1), rng.randrange(S+1)) for _ in range(4000)]
        for (l, m), (cap,) in zip(pairs, rows(self.exe, [request("A", *p) for p in pairs])):
            m = min(l, m)
            if 4*m <= l:
                self.assertEqual(cap, (l+1)//2)
            else:
                # Test both directions of the rounding error by squaring.
                residual = l+2*m-cap
                self.assertGreaterEqual(residual, 0)
                self.assertLessEqual(residual**2, 4*l*m)
                self.assertGreater((residual+2)**2, 4*l*m)

    def test_normalized_slabs(self):
        self.check_slabs("S")

    def test_mixed_differences(self):
        for tag in ("P", "R"):
            with self.subTest(kind=tag):
                self.check_slabs(tag)

    def check_slabs(self, tag):
        paired = tag != "S"
        rng = random.Random(65028)
        samples, queries = [], []
        for i in range(640):
            high, tight, both = (int(bool(i & mask)) for mask in (1, 2, 4))
            if tag == "R":
                both = 0
            j = (i//8) % 4
            h = circle(F(rng.randrange(401), 1000))
            n0 = circle(F(rng.randint(-400, 400), 1000))
            kap, p = circle(F(rng.randint(0, 121), 1000))
            lam, q = circle(F(rng.randint(0, 121), 1000))
            box = []
            for z, lo, hi in [(h[1]/h[0], 0, S), (p, 0, 240000), (q, 0, 240000),
                              (n0[1]/n0[0], -S, S)]:
                l, u = enclosure(z, rng.choice([0, 1, 100, 5000, 50000]))
                box.extend((max(lo, l), min(hi, u)))
                self.assertTrue(box[-2] <= z*S <= box[-1])
            l = rng.randint(1460000, 2650000) if high else rng.randint(0, 1400000)
            u = rng.randint(l, 2910000 if high else 1414213)
            d = rng.choice([1914214, 3*C//2])
            queries.append(request(tag, *box, j, high, tight, both, l, u, d))
            n = quarter(n0, j)
            samples.append((h, n, kap, p, lam, q, high, both, F(d, S), l, u))
        for case, output in zip(samples, rows(self.exe, queries)):
            h, n, kap, p, lam, q, high, both, d, l, u = case
            for t in (F(l, S), F(l+u, 2*S)):
                end = 1+3*output[0]
                cuts = list(zip(output[1:end:3], output[2:end:3], output[3:end:3]))
                self.assertEqual(len(cuts), output[0])
                output = output[end:]
                for ray in (n, quarter(n, 2)) if both else (n,):
                    for x, y in exact_vertices(h, ray, kap, p, lam, q, high, d, t, paired):
                        for a, b, c in cuts:
                            self.assertLessEqual(a*x+b*y, c)
            self.assertFalse(output)

    def test_truncated_chords(self):
        rng = random.Random(80327)
        examples = []
        for l in (0, 1, S//2, S-1, S, S+1, 2*S):
            for strips in ([], [(S, 0, S//2, S//2)], [(S, S, 0, 0)],
                           [(S, -S, S, S//2)]*3, [(0, S, S, -1)]):
                examples.append((circle(F(0)), 0, l, l, strips))
        for i in range(600):
            e = quarter(circle(F(rng.randint(-1000, 1000), 1000)), i % 4)
            l = rng.randrange(2*S)
            strips = []
            for _ in range(i % 6):
                a, b = rng.randint(-S, S), rng.randint(-S, S)
                c = rng.randrange(1, abs(a)+abs(b)+1)
                strips.append((a, b, c, rng.randint(-S//4, c)))
            examples.append((e, rng.randrange(8), l, rng.randint(0, l), strips))

        def query(e, padding, l, r, strips):
            box = [z for x in e for z in (x*S//1-padding, -(-x*S//1)+padding)]
            return request("C", *box, l, r, len(strips), *(v for cut in strips for v in cut))

        answers = rows(self.exe, [query(*case) for case in examples])
        for i, ((e, _, l, r, strips), answer) in enumerate(zip(examples, answers)):
            exact = cut_area(strips, e, l, F(0))
            for bound in answer[::2]:
                self.assertGreaterEqual(F(bound, S), exact)
                self.assertLessEqual(F(bound, S), exact + F(1, 1000))
            # Verify the bound on symmetric pairs at actual interior levels,
            # even when the middle polygon has collapsed.
            if i % 4 == 0:
                u = F(rng.randrange(501), 1000)
                pair = sum(cut_area(strips, e, l+(r-l)*t, t) for t in (u, 1-u))/2
                for cap in answer[1::2]:
                    self.assertGreaterEqual(F(cap, S), pair)

    def test_relative_signs(self):
        # Both slope signs of the narrow row and the reflected diagonal
        # in rows 9 and 10 matter even in the undirected steep test.
        trials = self.trials()
        cases = list(product(range(len(trials)), range(4), (-1, 1), (-1, 1)))
        queries = [request("O", *case) for case in cases]
        for (i, j, side, sign), out in zip(cases, rows(self.exe, queries)):
            a, b, extra, _, axis, _, wide, _ = trials[i]
            orient = 1 if wide else side
            self.assertEqual(out[:2], [a, b] if orient > 0 else [-b, -a])
            other = (-extra, S) if wide and side < 0 else (S, -orient*extra)
            expected = [quarter(tuple(sign*z for z in other), j),
                        quarter((S, orient*S), j),
                        (S, 0) if not i else quarter((S, orient*axis), j+1)]
            for k, vector in enumerate(expected):
                box = out[2+4*k:6+4*k]
                norm2 = dot(vector, vector)
                for v, lo, hi in zip(vector, box[::2], box[1::2]):
                    for z, n in ((lo, v*S), (-hi, -v*S)):
                        if z > 0:
                            self.assertGreater(n, 0)
                            self.assertLessEqual(z*z*norm2, n*n)
                        elif n < 0:
                            self.assertGreaterEqual(z*z*norm2, n*n)

    def check_opening(self, m, bound):
        """Verify bound >= max(0, (1 - sqrt(m^2 - 1))/m)."""
        self.assertGreaterEqual(bound, 0)
        self.assertGreaterEqual(m*m-1, max(0, 1-m*bound)**2)

    def test_endpoint_and_chord_bounds(self):
        rng = random.Random(60492)
        samples, queries = [], []
        for i in range(2400):
            limit = rng.randint(96000, 240000) if i % 2 else 240000
            k = isqrt(S*S-limit*limit)
            low = 2*S*S//isqrt(2*k*k-S*S)+1
            self.assertGreater((2*k*k-S*S)*low**2, 4*S**4)
            last = 2*((C*S+k-1)//k)
            # Stereographic parameters give rational p, q, kappa and lambda.
            def angle():
                u = rng.randint(0, limit//20)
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
                self.assertEqual(data[-1], 2*S*S//isqrt(2*k*k-S*S)+1)
                opening, width, val, strip = (F(a, S) for a in data[:-1])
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

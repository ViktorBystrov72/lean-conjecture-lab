"""Independent checks for the separation argument, including interior parameters."""

from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from math import isqrt
import random
import unittest

if __package__:
    from . import remote_separation as sep
else:
    import remote_separation as sep


def square_tail(a, b, x):
    """Exact area above x for a uniform point of the centered unit square."""
    a, b = sorted((abs(a), abs(b)), reverse=True)
    if x < 0:
        return 1-square_tail(a, b, -x)
    if 2*x >= a+b:
        return F(0)
    if 2*x <= a-b:
        return F(1, 2)-x/a
    return (a+b-2*x)**2/(8*a*b)


def reference_cap(point):
    """Evaluate (6) and (9)-(14) away from the integer mesh.

    Compare with a finer integration, evaluating positive parts in full
    precision and using a tighter denominator for the inclined slab.
    """
    e, p, q, j = point
    one, half, c = D(1), D('0.5'), D(2).sqrt()
    diameter = D(16)/3
    s = (diameter**2-e**2).sqrt()
    h = min(one, e+q*diameter)**2
    hole = s/diameter*(D('2.1902')-D('0.1428')*h+D('0.448')*e)
    k, g = (1-p*p).sqrt(), (1+p*p).sqrt()
    length = (2-j*j).sqrt()
    d = k*(D('1.924')+hole)/2
    if 2*d > 2*c+length or q*s > 1+e or p > q:
        return None

    depth = (D('0.718')+D('0.055')*h-3*p*p/8
             - D('0.34')*(diameter-k*s)-D('0.53')*e)
    shift = e+j/2+p*(length/2+D('0.75'))
    mu, gamma = (1-q*q).sqrt(), q/k

    def tail(z):
        return max(D(0), 1-2*max(D(0), z)/(length-p*j))**2/2

    centered = 2*tail(k/2)
    extra = 0
    if e <= D('0.25'):
        previous = 0
        for i in range(1, 201):
            u = D('0.72')*i/200
            stop = 2*max(D(0), u-shift)**2/3
            extra += (stop-previous)*2*min(centered, tail(u))
            previous = stop

    def loss(d0):
        value = extra
        for i in range(1, 65):
            gap = d0-depth*i/64
            if p*gap > k/2:
                paired = half+centered
            else:
                paired = min(half+centered, 2*(tail(k/2-p*gap)+tail(k/2+p*gap)))
            marker = min(1, D('0.828')*(1+(2*p*gap-k)/g))
            slab = min(1, D('0.828')*(mu-gamma*p-1+2*gamma*gap)/(mu+gamma*g))
            value += depth*max(paired, marker, slab)/64
        return value

    return (2*c+length-loss(d+loss(d)/2))/k-hole


class SeparationTest(unittest.TestCase):
    def test_constants(self):
        sep.geometric_margins()
        self.assertEqual(F(sep.D, sep.S), F(16, 3))
        self.assertEqual(F(sep.TRIAL, sep.S), F(481, 250))
        self.assertGreater(F(16535597123, 8589934592), F(481, 250))

    def test_weighted_balls(self):
        rng = random.Random(217)
        for _ in range(500):
            l, k = F(rng.randint(6, 100), 5), F(rng.randint(5, 70), 5)
            u = (F(rng.randint(-40, 40), 9), F(rng.randint(-9, 9), 9),
                 F(rng.randint(-20, 20), 9))
            v = (F(rng.randint(-9, 9), 9), F(rng.randint(-40, 40), 9),
                 u[2]+F(rng.randint(-9, 9), 9))
            n = 2*l*k+l+k
            w = l*(k+1)/n
            d = sum((x-y)**2 for x, y in zip(u, v))
            z = (u[2]-v[2])**2
            self.assertGreaterEqual(sum(((1-w)*x+w*y)**2 for x, y in zip(u, v)),
                                    (l*k-1)*((d-z)*l*k/n-l-k)/n)
            # Match the two-material-endpoint formula in CHORD_PROFILE.md.
            t = min(w, 1-w)
            tau = l*k*(l*k-1)/n**2
            self.assertTrue(0 < tau < t*t)
            self.assertEqual(tau*(d-1-1/(t*t-tau)-1/((1-t)**2-tau)),
                             (l*k-1)*((d-1)*l*k/n-l-k)/n)

    def test_corner_visits(self):
        rng = random.Random(397)

        def unit():
            return F(rng.randint(0, 13), 13)

        def point(upper):
            if upper:
                return unit(), 1+4*unit(), unit()
            return -4*unit(), unit(), unit()

        # Both ends above the corner, both left, or one in each arm.
        # The displacement assigned the unit bound can change axes.
        for first in (False, True):
            for last in (False, True):
                for _ in range(150):
                    p, q = point(first), point(last)
                    b = unit(), unit(), unit()
                    l, k = 1+5*unit(), 2+3*unit()
                    d = sum((x-y)**2 for x, y in zip(p, q))
                    a = sum((x-y)**2 for x, y in zip(p, b))
                    c = sum((x-y)**2 for x, y in zip(q, b))
                    h = (p[2]-q[2])**2
                    cost = 1/k-l+1/l-k-(l*k-1)*h/(2*l*k+l+k)
                    self.assertLessEqual(d+cost, (1+1/l)*a+(1+1/k)*c)

    def test_bin_interpolation(self):
        count = 0
        for n in (8000, 11500):
            for i in range(19*n//100, n//2, 11):
                result = sep.disk(i, n)
                if result is None:
                    continue
                count += 1
                (r, s), side = result
                t = F(i, n)
                l, k = sep.tangent(t, sep.S**2//2)
                a, b = 1+1/l, 1+1/k
                w = b/(a+b)
                self.assertGreaterEqual(F(side, sep.S), (1-w)*F(66, 100))
                for h in (F(0), F(1, 3), F(1)):
                    rr = F(r*r, sep.S**2)*(1-h)+F(s*s, sep.S**2)*h
                    for length in (F(16, 3), F(17, 3)):
                        # Recover the ball from weighted squared distances.
                        tilt = h*(length*3/16)**2
                        cost = 1/k-l+1/l-k-tilt*(l*k-1)/(2*l*k+l+k)
                        bound = (length**2+cost)/(a+b)-w*(1-w)*length**2
                        for j in (0, 1):
                            self.assertLess(rr+(F(i+j, n)-w)**2*length**2, bound)
                    for u in (F(0), F(7, 20), F(2)):
                        budget = (F(16, 3)*t-F(718, 1000)-F(55, 1000)*h
                                  - F(2, 5)*max(0, t-F(34, 100))+3*u*u/8)
                        self.assertGreater(budget, 0)
                        self.assertGreaterEqual(budget**2, rr*(1+u*u))
        self.assertGreater(count, 500)

    def test_corner_gain(self):
        # Outward upper area from a separate unit-pixel count. At a
        # column start, round the height upwards to the next lattice row.
        def upper_area(r, x, y):
            return sum(min(b, isqrt(r*r-i*i)+1)
                       for a in (x, sep.S-x) for b in (y, sep.S-y)
                       for i in range(0, min(a, r), stride))*stride

        rng = random.Random(16003)
        stride = 2500
        for _ in range(120):
            r = rng.randint(1, 4_000_000)
            side = rng.randint(990_000, 1_610_000)
            x = rng.randint(0, side)
            y = rng.randint(0, side-x)
            a, b = sep.areas(r, side, 48)
            self.assertLessEqual(a+b*(x+y), upper_area(r, x, y))

    def test_all_projection_regimes(self):
        for i in range(35):
            t = F(i, 80)
            a, b = (1-t*t)/(1+t*t), 2*t/(1+t*t)
            for x in [F(j, 32) for j in range(-24, 25)]+[(a-b)/2, (a+b)/2]:
                exact = square_tail(a, b, x)
                linear = min(1, F(207, 250)*max(0, F(1, 2)-x))
                corner = max(0, 1-2*max(0, x)/(a+b))**2*F(1, 2)
                self.assertGreaterEqual(exact, max(linear, corner))

    def test_interval_caps(self):
        rng = random.Random(85306)
        checked = 0
        with localcontext() as ctx:
            ctx.prec = 55
            for i in range(360):
                e = rng.randrange(sep.E_MAX+1)
                p = rng.randrange(0, sep.P_MAX+1)
                q = rng.randrange(p, sep.P_MAX+1)
                j = rng.randrange(sep.S+1)
                if i < 120:
                    e = rng.randrange(25000)
                    p = rng.randrange(0, 180000)
                    q = rng.randrange(p, 310000)
                    j = rng.randrange(0, 620000)
                point = (e, p, q, j)
                ref = reference_cap(tuple(D(v)/sep.S for v in point))
                if ref is None:
                    continue
                checked += 1
                for width in (0, 15000):
                    box = tuple((max(0, v-rng.randint(0, width)),
                                 min(hi, v+rng.randint(0, width)))
                                for v, hi in zip(point, (sep.E_MAX, sep.P_MAX, sep.P_MAX, sep.S)))
                    bound = sep.cap(box, 16, 50)
                    self.assertGreaterEqual(D(bound)/sep.S, ref, (box, point))
        self.assertGreater(checked, 120)


if __name__ == "__main__":
    unittest.main()

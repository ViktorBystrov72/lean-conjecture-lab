"""Differentiate exact polygon integrals and independently evaluate (3)."""

from fractions import Fraction as Q
from itertools import combinations
from random import Random

from slab_moments_check import cross, edges, hull, mix

BOX = Q(50)


class Jet:
    """Coefficients through quadratic order in the change of the slopes."""
    def __init__(self, a, b=0, c=0):
        self.a, self.b, self.c = Q(a), Q(b), Q(c)

    def __add__(self, r):
        return Jet(self.a+r.a, self.b+r.b, self.c+r.c)

    def __sub__(self, r):
        return Jet(self.a-r.a, self.b-r.b, self.c-r.c)

    def __mul__(self, r):
        return Jet(self.a*r.a, self.a*r.b+self.b*r.a,
                   self.a*r.c+self.b*r.b+self.c*r.a)

    def __truediv__(self, r):
        a = self.a/r.a
        b = (self.b-a*r.b)/r.a
        return Jet(a, b, (self.c-a*r.c-b*r.b)/r.a)


def test(q, direction=(0, 0)):
    """v, f and their derivatives along direction."""
    x, y = q
    a, b = direction
    w = x*(8-x)*y*(8-y)
    dw = a*(8-2*x)*y*(8-y) + b*(8-2*y)*x*(8-x)
    return tuple((w*s, dw*s+w*ds) for s, ds in
                 ((x+2*y+1, a+2*b), (3*x-y, 3*a-b), (5*x-7, 5*a)))


def motion(rec):
    x, y, z, b = rec
    u, v, f = test((x, y))
    return Jet(x, u[0]), Jet(y, v[0]), Jet(z, f[0], b/2)


def height(r, p):
    return r[0]*p[0]+r[1]*p[1]-r[2]


def volume(records):
    """Clip by moving halfplanes and integrate each affine piece."""
    planes = [motion(r) for r in records]
    vol = Jet(0)
    for i, u in enumerate(planes):
        poly = [(Jet(s*BOX), Jet(t*BOX)) for s, t in
                [(-1, -1), (1, -1), (1, 1), (-1, 1)]]
        for j, v in enumerate(planes):
            if j == i:
                continue
            clip = []
            for p, q in edges(poly):
                a, b = height(u, p)-height(v, p), height(u, q)-height(v, q)
                assert a.a and b.a
                if a.a > 0:
                    clip.append(p)
                if (a.a < 0) != (b.a < 0):
                    k = a/(a-b)
                    clip.append((p[0]+k*(q[0]-p[0]), p[1]+k*(q[1]-p[1])))
            poly = clip
        for p, q in edges(poly):
            det = p[0]*q[1]-p[1]*q[0]
            vol = vol+det*(height(u, p)+height(u, q)-u[2])/Jet(6)
    return 2*vol.c


def slope_cell(r, records):
    """Static cell from all pairs of bounding lines, without moving clips."""
    x, y, z, _ = r
    limits = [(X-x, Y-y, Z-z) for X, Y, Z, _ in records if (X, Y) != (x, y)]
    limits.extend([(1, 0, BOX), (-1, 0, BOX), (0, 1, BOX), (0, -1, BOX)])
    vertices = []
    for (a, b, c), (u, v, w) in combinations(limits, 2):
        d = a*v-b*u
        if d:
            p = (c*v-b*w)/d, (a*w-c*u)/d
            if all(A*p[0]+B*p[1] <= C for A, B, C in limits):
                vertices.append(p)
    return hull(vertices)


def work(q, p, direction=None):
    values = test(q, direction or (0, 0))
    j = int(direction is not None)
    return p[0]*values[0][j]+p[1]*values[1][j]-values[2][j]


QUAD = tuple((Q(i, 8), Q(m, 28350)) for i, m in enumerate(
    [989, 5888, -928, 10496, -4540, 10496, -928, 5888, 989]))


def interfaces(records):
    faces = [slope_cell(r, records) for r in records]
    exact = -sum(r[3]*sum(cross((0, 0), a, b) for a, b in edges(face))/2
                 for r, face in zip(records, faces))
    bound = exact
    for i, j in combinations(range(len(records)), 2):
        edge = sorted(set(faces[i]) & set(faces[j]))
        if len(edge) < 2:
            continue
        assert len(edge) == 2
        p, r = edge
        s, t = records[i][:2], records[j][:2]
        delta = t[0]-s[0], t[1]-s[1]
        ratio = abs((r[1]-p[1])/delta[0] if delta[0] else (r[0]-p[0])/delta[1])
        for z, k in [(p, 1), (mix(p, r, Q(1, 2)), 4), (r, 1)]:
            left = (work(s, z)-work(t, z))**2
            right = sum(w*work(mix(s, t, a), z, delta)**2 for a, w in QUAD)
            assert left <= right
            exact += left*ratio*k/6
            bound += right*ratio*k/6
    return exact, bound


def main():
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    for i in range(10):
        assert sum(w*x**i for x, w in QUAD) == Q(1, i+1)
    rng = Random(323679)
    for n in range(32):
        slopes = [(0, 0), (0, 8), (8, 0), (8, 8)]
        slopes.extend(rng.sample([(i, j) for i in range(1, 8) for j in range(1, 8)], 5))
        data = [(Q(x), Q(y), x*x+y*y+Q(rng.randrange(1, 100003), 700001),
                 Q(0 if i < 4 else rng.randrange(-10**7, 10**7)))
                for i, (x, y) in enumerate(slopes)]
        computed = volume(data)
        exact, bound = interfaces(data)
        assert computed == exact < bound, (n, computed, exact, bound)
    print("Checked 32 moving envelopes including both velocity components. "
          "All derivatives agree with the interfaces, all energy bounds strict.")


if __name__ == "__main__":
    main()

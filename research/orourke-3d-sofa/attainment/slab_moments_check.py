"""Rational checks of the section formula in SLAB_MOMENTS.md."""

from fractions import Fraction as Q
from itertools import combinations
from random import Random


def cross(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def hull(points):
    points = sorted(set(points))
    result = []
    for seq in (points, reversed(points)):
        chain = []
        for p in seq:
            while len(chain) >= 2 and cross(*chain[-2:], p) <= 0:
                chain.pop()
            chain.append(p)
        result.extend(chain[:-1])
    return result


def edges(poly):
    return zip(poly, poly[1:] + poly[:1])


def evaluation(plane, point):
    x, t = point
    a, b, z = plane
    return x * a + t * b + z


def test(x, t):
    return (x * (1-x) * t * (1-t))**2


def test_x(x, t):
    return 2 * x * (1-x) * (1-2*x) * (t * (1-t))**2


def mix(p, q, f):
    return tuple(a + (b-a) * f for a, b in zip(p, q))


# Exact integral of a polynomial of degree at most 7 on [0,1].
QUADRATURE = tuple((Q(i, 6), Q(k, 840))
                   for i, k in enumerate([41, 216, 27, 272, 27, 216, 41]))


def face_moments(planes):
    """Find vertices by triples of planes and integrate over the dual faces."""
    vertices = set()
    for u, v, w in combinations(planes, 3):
        det = cross(u, v, w)
        if not det:
            continue
        x = ((u[2]-v[2]) * (w[1]-u[1]) - (u[2]-w[2]) * (v[1]-u[1])) / det
        t = ((v[0]-u[0]) * (u[2]-w[2]) - (w[0]-u[0]) * (u[2]-v[2])) / det
        if 0 < x < 1 and 0 < t < 1:
            vertices.add((x, t))

    moments = [Q(0)] * 3
    for p in vertices:
        val = max(evaluation(u, p) for u in planes)
        face = hull(u[:2] for u in planes if evaluation(u, p) == val)
        if len(face) < 3:
            continue
        # Oriented triangles with one vertex at the material origin.
        for a, b in edges(face):
            weight = cross((0, 0), a, b) * test(*p) / 2
            moments[0] += weight
            moments[1] += weight * (a[0] + b[0]) / 3
            moments[2] += weight * (a[0]**2 + a[0]*b[0] + b[0]**2) / 6
    return moments


def cell(plane, planes):
    poly = [(Q(i), Q(j)) for i, j in [(0, 0), (1, 0), (1, 1), (0, 1)]]
    for other in planes:
        if other == plane:
            continue
        new = []
        for p, q in edges(poly):
            a = evaluation(plane, p) - evaluation(other, p)
            b = evaluation(plane, q) - evaluation(other, q)
            if a >= 0:
                new.append(p)
            if (a < 0) != (b < 0):
                new.append(mix(p, q, a / (a-b)))
        poly = new
    return hull(poly)


def section_moments(planes):
    """Clip slope cells, then use section jumps and Green's formula."""
    result = [Q(0)] * 3
    for u in planes:
        poly = cell(u, planes)
        if len(poly) < 3:
            continue
        X = u[0]
        for p, q in edges(poly):
            dx = q[0] - p[0]
            if not dx:
                continue
            midpoint = mix(p, q, Q(1, 2))
            val = evaluation(u, midpoint)
            tied = [z for z in planes if evaluation(z, midpoint) == val]
            bottom, top = min(tied, key=lambda z: z[1]), max(tied, key=lambda z: z[1])
            dY = top[1]-bottom[1] if u == bottom else Q(0)
            # The transpose of test_x is test_t.
            ds = sum(k * test_x(*mix(p, q, a)) for a, k in QUADRATURE)
            dt = sum(k * test_x(*reversed(mix(p, q, a))) for a, k in QUADRATURE)
            for n in range(3):
                result[n] += dt * dx * X**(n+2) / ((n+1)*(n+2))
                if dY:
                    first = sum(k * (X + a * (top[0]-X))**(n+1) for a, k in QUADRATURE)
                    result[n] -= ds * abs(dx) * dY * first / (n+1)
    return result


def cases():
    yield [(0, 0, 0), (2, 0, -1), (0, 2, -1), (2, 2, -2)]
    yield [(0, 0, 0), (1, 1, -1), (2, 2, -2)]
    yield [(0, 0, 0), (3, -1, -1), (-1, 3, -1), (2, 2, -2), (1, 1, -1)]
    yield [(0, 0, 0), (3, 0, -1)]
    rng = Random(51773)
    for _ in range(160):
        # Tangent planes at varying slopes give populated cells.
        pairs = sorted({(rng.randint(-3, 17), rng.randint(-3, 17)) for _ in range(9)})
        yield [(28*x, 28*t, -x*x-t*t + rng.randint(-8, 8)) for x, t in pairs]


def main():
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    for j in range(8):
        assert sum(k * a**j for a, k in QUADRATURE) == Q(1, j+1)
    positive = 0
    for count, record in enumerate(cases(), 1):
        planes = sorted(set(tuple(map(Q, p)) for p in record))
        left = face_moments(planes)
        right = section_moments(planes)
        assert left == right, (count, planes, left, right)
        assert left[0] >= 0 and left[2] >= 0
        positive += bool(left[0])
    print(f"Checked {count} supports, {positive} with positive weighted area, "
          "three exact moments each.")


if __name__ == "__main__":
    main()

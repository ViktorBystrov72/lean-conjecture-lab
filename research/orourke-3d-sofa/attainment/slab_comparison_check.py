"""Exact polygon checks for (2) of SLAB_COMPARISON.md on the unit square."""

from fractions import Fraction as Q
from random import Random

from slab_moments_check import cell, cross, edges, evaluation, hull, mix

ZERO = Q(0)


def value(planes, p):
    return max(evaluation(plane, p) for plane in planes)


def subdivide(planes):
    cells = [(u, cell(u, planes)) for u in planes]
    vertices = {p for _, poly in cells for p in poly}
    masses = {}
    ridges = []
    for p in vertices:
        if not all(0 < x < 1 for x in p):
            continue
        top = value(planes, p)
        face = hull(a[:2] for a in planes if evaluation(a, p) == top)
        masses[p] = sum(cross((0, 0), a, b) for a, b in edges(face)) / 2
    for u, poly in cells:
        if len(poly) < 3:
            continue
        for p, q in edges(poly):
            if p >= q:
                continue
            mid = mix(p, q, Q(1, 2))
            if not all(0 < x < 1 for x in mid):
                continue
            face = [v for v in planes if evaluation(v, mid) == evaluation(u, mid)]
            # Length of the jump of the normal derivative divided by edge length.
            i = 0 if q[1] != p[1] else 1
            ratio = max(abs((v[i]-u[i]) / (q[1-i]-p[1-i])) for v in face)
            assert ratio > 0
            ridges.append((p, q, ratio))
    return vertices, masses, ridges


def ridge_energy(ridges, other, diff):
    result = ZERO
    for p, q, ratio in ridges:
        cuts = {ZERO, Q(1)}
        for i, u in enumerate(other):
            for v in other[:i]:
                a = evaluation(u, p)-evaluation(v, p)
                b = evaluation(u, q)-evaluation(v, q)
                if a*b < 0:
                    cuts.add(a/(a-b))
        cuts = sorted(cuts)
        for t, s in zip(cuts, cuts[1:]):
            a, b = diff(mix(p, q, t)), diff(mix(p, q, s))
            # Positive fraction times the full squared tangential derivative.
            result += ratio*(b-a)*(max(b, ZERO)-max(a, ZERO))/(s-t)
    return result


def check(first, second, exact=False):
    u, v = (sorted({tuple(map(Q, plane)) for plane in group})
            for group in (first, second))
    a, mu, ru = subdivide(u)
    b, mv, rv = subdivide(v)

    def raw(p):
        return value(u, p)-value(v, p)

    # A convex function minus a plane reaches its maximum at a vertex.
    m = max(raw(p) for p in b if not all(0 < x < 1 for x in p))
    assert all(raw(p) <= m for p in a if not all(0 < x < 1 for x in p))

    def diff(p):
        return raw(p)-m

    work = sum(max(diff(p), ZERO)*(mv.get(p, ZERO)-mu.get(p, ZERO)) for p in a | b)
    assert 2*work == ridge_energy(ru, v, diff)+ridge_energy(rv, u, diff)
    assert work >= 0
    positive = False
    for p in b:
        h = diff(p)
        if h > 0:
            positive = True
            x, t = p
            # Vertices of the polar of a translated axis-aligned unit square.
            bound = h**3/(2*x*(1-x)*t*(1-t))
            assert work >= bound, (u, v, p, work, bound)
            if exact:
                assert work == bound
    assert (work > 0) == positive
    return positive


def main():
    if not __debug__:
        raise RuntimeError("Checks require assertions")
    cones = 0
    for i in range(1, 7):
        for j in range(1, 7):
            a, b = Q(i, 7), Q(j, 7)
            cone = [(-1/a, 0, 0), (1/(1-a), 0, -1/(1-a)),
                    (0, -1/b, 0), (0, 1/(1-b), -1/(1-b))]
            assert check([(0, 0, 0)], cone, exact=True)
            cones += 1
    rng = Random(675044)

    def family():
        return [(20*x, 20*t, -x*x-t*t+rng.randint(-10, 10))
                for x, t in [(rng.randint(0, 10), rng.randint(0, 10))
                             for _ in range(8)]]

    positive = 0
    total = 0
    for _ in range(80):
        u, v = family(), family()
        for c, d in [(u, v), (v, u), (u[:3]+v[:1], v), (v[:1], v)]:
            positive += check(c, d)
            total += 1
    assert 0 < positive < total
    print(f"Checked {cones} sharp cones and {total} ordered pairs "
          f"({positive} positive). Vertex integrals equal half the edge energy.")


if __name__ == "__main__":
    main()

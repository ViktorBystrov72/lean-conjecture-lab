"""Finite rational tests for the two-turn problem at any positive gap.

See REMOTE_ENCLOSURES.md. The general maximum is exponential in the
number of sites. The local tests and decoding of a supplied walk only
need linear work per cell. No floating-point decisions are made.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from heapq import heappop, heappush
from itertools import combinations, product

if __package__:
    from . import remote_grid as grid
else:
    import remote_grid as grid


def positive(n):
    if not isinstance(n, int) or n <= 0:
        raise ValueError("positive integer grid size required")


def gap(M):
    if not isinstance(M, (int, F)) or M <= 0:
        raise ValueError("positive rational gap required")
    return F(M)


def material(n, points):
    positive(n)
    points = frozenset(points)
    if not all(
        len(p) == 3 and all(isinstance(i, int) and 0 <= i < end
            for i, end in zip(p, (6*n, n, n))) for p in points
    ) or not grid.connected(points):
        raise ValueError("expected a nonempty connected selection in the material grid")
    return points


@dataclass(frozen=True)
class Bounds:
    """All gap-dependent tests on a cell reduce to one closed interval."""

    least: F
    greatest: F | None
    initial: bool
    final: bool
    excess: F

    def allows(self, M):
        return self.least <= M and (self.greatest is None or M <= self.greatest)


def extrema(n, points, q):
    """In units of 1/(n|q|²), ignoring a translation common to the sites."""
    coordinates = [grid.rotate(q, p) for p in points]
    if not coordinates:
        raise ValueError("empty selection")
    xs, ys, zs = zip(*coordinates)
    target = (n+8)*sum(a*a for a in q)
    xmax, ymin, ymax, zmin = max(xs), min(ys), max(ys), min(zs)
    left = max((2*y for x, y, _ in coordinates if 2*(xmax-x) > target), default=None)
    right = min((2*y for _, y, z in coordinates if 2*(z-zmin) > target), default=None)
    widths = 2*(xmax-min(xs)), 2*(ymax-ymin), 2*(max(zs)-zmin)
    return target, widths, 2*xmax, 2*ymin, 2*ymax, 2*zmin, left, right


def bounds(n, points, q):
    """Return None if the two single-wing tests fail or the interval is empty."""
    threshold, (x, y, z), _, bottom, top, _, left, right = extrema(n, points, q)
    if ((left is not None and left-bottom > threshold) or
            (right is not None and top-right > threshold)):
        return None
    norm = sum(a*a for a in q)
    scale = n*norm
    lo = max(F(0), F(y-(2*n+8)*norm, scale))
    hi = None
    if left is not None and right is not None:
        hi = F(right-left+8*norm, scale)
        if hi < lo or hi <= 0:
            return None
    return Bounds(lo, hi, max(y, z) <= threshold, max(x, y) <= threshold,
                  F(max(0, max(x, y)-threshold), scale))


def check_walk(n, M, points, walk):
    """Validate the selection and return a consistently signed walk."""
    M = gap(M)
    points = material(n, points)
    m = 80*n
    signed = []
    for i, center in enumerate(walk):
        q = grid.canonical(tuple(center), m)
        if i:
            _, q = grid.joint(signed[-1], q, m)
        elif q[0] != m or any(abs(x) != 1 for x in q[1:]):
            raise ValueError("initial cell misses the identity")
        b = bounds(n, points, q)
        if b is None or not b.allows(M):
            raise ValueError(f"infeasible cell at {i}")
        if not i and not b.initial:
            raise ValueError("invalid entrance")
        signed.append(q)
    if not signed or not b.final:
        raise ValueError("missing exit")
    return signed


def find_walk(n, M, points):
    """Exhaust all reachable cells if needed. Prefer small exit-width excess."""
    M = gap(M)
    points = material(n, points)
    m = 80*n
    previous = {}
    queue = []
    seen = set()

    def add(q, parent):
        if q in seen:
            return
        seen.add(q)
        b = bounds(n, points, q)
        if b is None or not b.allows(M) or (parent is None and not b.initial):
            return
        previous[q] = parent
        heappush(queue, (b.excess, q))

    for signs in product((-1, 1), repeat=3):
        add((m, *signs), None)
    while queue:
        excess, q = heappop(queue)
        if not excess:
            path = []
            while q is not None:
                path.append(q)
                q = previous[q]
            return path[::-1]
        for other in grid.neighbors(q, m):
            add(other, q)
    return None


def full_walk(n, M):
    """Three interval certificates suffice for the entire grid at level two."""
    M = gap(M)
    if n == 1:
        return [(80, 1, 1, d) for d in range(1, 22, 2)]
    if n != 2:
        raise ValueError("the full-grid witnesses are for levels one and two")
    m = 160
    if M >= 6:
        # Turn in xy and then in yz.
        return ([(m, 1, -1, d) for d in range(1, m, 2)]
                + [(m, b, -b, m-1) for b in range(3, m, 2)])
    # Start with a yaw. Turn around the y-axis, rounding to odd centers.
    # Undo the yaw at the far end. Both wings can be active on the middle arc.
    d = 1 if M <= 3 else 67
    return ([(m, -1, -1, j) for j in range(1, d+1, 2)]
            + [(m, -(2*(d*t//(2*m))+1), -t, d) for t in range(3, m, 2)]
            + [(m, -j, 1-m, j) for j in range(d-2, 0, -2)])


def coefficient(n, M):
    """Return an optimizing selection and path. Use only at tiny sizes."""
    positive(n)
    M = gap(M)
    box = tuple(grid.sites(n))
    if n <= 2:
        return box, check_walk(n, M, box, full_walk(n, M))
    for size in range(len(box), 0, -1):
        for points in combinations(box, size):
            if grid.connected(points):
                walk = find_walk(n, M, points)
                if walk:
                    return points, check_walk(n, M, points, walk)
    raise ArithmeticError("one site always passes")


def estimate(n, M):
    points, _ = coefficient(n, M)
    return F(8*len(points), n**3)


def enclosures(n, M):
    """Return the open witness volume and the upper bound on the relaxed maximum."""
    positive(n)
    M = gap(M)
    rho = 1+F(16, n)
    return estimate(n, (M+1)*rho**2-1)/rho**6, estimate(n, M)


def table(n):
    """Entry n is a sentinel for the end x=1. The table need not be monotone."""
    positive(n)
    row = [F(9)]
    for j in range(1, n):
        M = F(j, n-j)
        row.append(min(F(9), estimate(n, M)/(1+M)**3))
    return row + [F(0)]


def cutoff_interval(row, r):
    """Bracket the compact critical length at a positive normalized volume."""
    r = gap(r)
    n = len(row)-1
    positive(n)
    last = max(j for j, u in enumerate(row) if not j or u >= r)
    return max(F(0), F(last-16, n)), min(F(1), F(last+1, n))


def clearance_interval(row, M, volume):
    """Bracket the signed limiting radius. Negative means even zero is too much."""
    M = gap(M)
    r = gap(volume)/(M+1)**3
    return tuple(((M+1)*x-M)/2 for x in cutoff_interval(row, r))


def placement(n, M, points, q, stage):
    """Translation for the padded centers, before division by rho."""
    norm = sum(a*a for a in q)
    scale = n*norm
    _, _, xmax, bottom, top, zmin, _, right = extrema(n, points, q)
    e = F(4, n)
    y = -e-F(bottom, scale)
    if stage == "exit":
        y = M+2+e-F(top, scale)
    elif stage == "cell" and right is not None:
        y = max(y, M+1-e-F(right, scale))
    t = (1+e-F(xmax, scale), y, -e-F(zmin, scale))
    center = grid.rotate(q, (1, 1, 1))
    return tuple(b-F(a, scale) for a, b in zip(center, t))


def press(n, points, q, rho):
    """Compute the common x,z wall translations of the entire decoded body."""
    scale = n*sum(a*a for a in q)*rho
    # For each direction take separate support over center points and cube offsets.
    sites = [grid.rotate(q, tuple(2*i+1 for i in p)) for p in points]
    offsets = [grid.rotate(q, v) for v in product((-1, 1), repeat=3)]
    x = sum(max(v[0] for v in values) for values in (sites, offsets))
    z = sum(min(v[2] for v in values) for values in (sites, offsets))
    return 1-x/scale, -z/scale


def decode(n, M, points, walk):
    """Return the shorter gap, body volume and rational pose waypoints.

    The body consists of the selected cubes of side 2/(n+16) based at
    2*i/(n+16). Linearly interpolate quaternion and translation on
    each leg, using the homogeneous rotation H(q)/|q|².
    """
    M = gap(M)
    points = material(n, points)
    walk = check_walk(n, M, points, walk)
    rho = 1+F(16, n)
    L = (M+1)/rho-1
    if L <= 0:
        raise ValueError("the decoded gap must be positive")

    def translate(q, stage):
        t = placement(n, M, points, q, stage)
        return tuple((b+F(8, n))/rho for b in t)

    m = 80*n
    q = (m, 0, 0, 0)
    x, y, z = translate(walk[0], "entry")
    steps = [(q, (x-1, y, z))]

    def slide(q, target):
        x, z = press(n, points, q, rho)
        steps.extend([(q, (x, steps[-1][1][1], z)), (q, (x, target[1], z)), (q, target)])

    for i, center in enumerate(walk):
        if i:
            q, _ = grid.joint(walk[i-1], center, m)
            steps.append((q, steps[-1][1]))
        target = translate(center, "cell")
        slide(q, target)
        steps.append((center, target))
    slide(walk[-1], translate(walk[-1], "exit"))
    return L, F(8*len(points), (n+16)**3), steps


if __name__ == "__main__":
    for n in (1, 2):
        selection, path = coefficient(n, 4)
        print(f"B_{n}(4) = {len(selection)} via {len(path)} cells")

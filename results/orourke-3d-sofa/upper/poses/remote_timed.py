"""Check rational time tables for ordinary passage. See REMOTE_TIMED.md.

A table uses translations in units of 1/n. Each quaternion is an integer
facet center. A single successful level is only an outer test.
"""

from __future__ import annotations

from fractions import Fraction as F
from itertools import product
from math import ceil

if __package__:
    from . import remote_grid as grid
    from .remote_gap import gap
else:
    import remote_grid as grid
    from remote_gap import gap


def natural(x):
    return type(x) is int and x >= 0


def table(n, R, samples):
    """Validate and canonicalize the n+1 rational poses."""
    if not natural(n) or not n or not natural(R):
        raise ValueError("expected a positive resolution and a nonnegative integer radius")
    poses = []
    for q, t in samples:
        q, t = tuple(q), tuple(t)
        if not all(type(x) is int for x in q+t):
            raise ValueError("expected integer pose data")
        if len(t) != 3 or any(abs(x) > n*R for x in t):
            raise ValueError("invalid translation")
        poses.append((grid.canonical(q, 80*n), t))
    if len(poses) != n+1:
        raise ValueError("expected n+1 poses")
    return poses


def coordinates(n, q, t):
    """All 12 entries of a pose, with matrix entries in column order."""
    norm = sum(a*a for a in q)
    return (tuple(F(x, norm) for u in ((1, 0, 0), (0, 1, 0), (0, 0, 1))
                  for x in grid.rotate(q, u)) + tuple(F(x, n) for x in t))


def slopes(n, poses):
    """Least integer slope at each accuracy for a validated table.

    For a given time lag all pairs have the same right hand side.
    Taking the largest change at each lag costs quadratic work in n.
    """
    rows = [coordinates(n, q, t) for q, t in poses]
    changes = [max(abs(u-v) for a in range(n+1-lag)
                   for u, v in zip(rows[a], rows[a+lag])) for lag in range(1, n+1)]
    return tuple(max(0, max(ceil((n*d-4-F(n, j+1))/lag)
                            for lag, d in enumerate(changes, 1))) for j in range(n))


def keep(n, M, a, q, t):
    """Build the wall predicate for one time using cleared denominators."""
    norm = sum(x*x for x in q)
    r, s = M.numerator, M.denominator
    lo = -5*norm
    hi = (n+5)*norm
    upper = (r*n+(2*n+5)*s)*norm
    gate = (r*n+(n-5)*s)*norm
    tx, ty, tz = (x*norm for x in t)

    def test(i):
        x, y, z = grid.rotate(q, tuple(2*j+1 for j in i))
        x, y, z = x+tx, y+ty, z+tz
        if x > hi or y < lo or y*s > upper or z < lo:
            return False
        if a == 0:
            return x <= -lo and y <= hi and z <= hi
        if a == n:
            return x >= lo and y*s >= gate
        return (x >= lo or y <= hi) and (z <= hi or y*s >= gate)
    return test


def pointwise_mask(n, M, poses):
    """Intersect the allowed sites, starting with the two endpoint tests."""
    first = keep(n, M, 0, *poses[0])
    last = keep(n, M, n, *poses[-1])
    allowed = {p for p in grid.sites(n) if first(p) and last(p)}
    for a in range(1, n):
        if not allowed:
            break
        legal = keep(n, M, a, *poses[a])
        allowed = {p for p in allowed if legal(p)}
    return allowed


# Prefer steps with fewer incoming lattice lines in the 6n by n by n box.
STEPS = tuple(sorted((k for k in product((-1, 0, 1), repeat=3) if any(k)),
                     key=lambda k: abs(k[0])+6*(abs(k[1])+abs(k[2]))))


def direction(q):
    """Pick a material step increasing world x, decreasing y and increasing z."""
    for k in STEPS:
        x, y, z = grid.rotate(q, k)
        if x > 0 and y < 0 and z > 0:
            return k
    raise ValueError("expected a nonzero quaternion")


def lines(n, k):
    """Start and last inclusive index of each lattice line in direction k."""
    sizes = (6*n, n, n)
    axes = [range(d) for d in sizes]
    active = [i for i, step in enumerate(k) if step]
    for i in active:
        # Remove each incoming face after visiting it, including its edges.
        start = 0 if k[i] > 0 else sizes[i]-1
        axes[i] = (start,)
        for p in product(*axes):
            yield p, min(sizes[j]-1-p[j] if k[j] > 0 else p[j] for j in active)
        axes[i] = range(1, sizes[i]) if k[i] > 0 else range(sizes[i]-1)


def interval(n, M, a, q, t, k):
    """Inclusive integer bounds for the pose on p + h k. Empty if left > right."""
    norm = sum(x*x for x in q)
    r, s = M.numerator, M.denominator
    lo, hi = -5*norm, (n+5)*norm
    upper = (r*n+(2*n+5)*s)*norm
    gate = (r*n+(n-5)*s)*norm
    tx, ty, tz = (x*norm for x in t)
    u, neg_v, w = grid.rotate(q, k)
    u, v, w = 2*u, -2*neg_v, 2*w
    if min(u, v, w) <= 0:
        raise ValueError("the step must increase x and z and decrease y")

    def bounds(p):
        x, y, z = grid.rotate(q, (2*p[0]+1, 2*p[1]+1, 2*p[2]+1))
        x, y, z = x+tx, y+ty, z+tz
        # Store the negative of each ceiling as a floor until the last step.
        neg_left = min((upper-y*s)//(v*s), (z-lo)//w)
        right = min((hi-x)//u, (y-lo)//v)
        if a == 0:
            return -min(neg_left, (hi-y)//v), min(right, (hi-z)//w, (-lo-x)//u)
        if a == n:
            return -min(neg_left, (x-lo)//u), min(right, (y*s-gate)//(v*s))
        return (-min(neg_left, max((x-lo)//u, (hi-y)//v)),
                min(right, max((y*s-gate)//(v*s), (hi-z)//w)))
    return bounds


def sections(n, k, tests):
    """Index nonempty sections by the two coordinates at signed height zero."""
    axis = next(i for i in range(3) if k[i])
    i, j = (axis+1) % 3, (axis+2) % 3
    spans = {}
    count = 0
    for p, end in lines(n, k):
        start = 0
        for test in tests:
            left, right = test(p)
            start, end = max(start, left), min(end, right)
            if start > end:
                break
        else:
            h = k[axis]*p[axis]
            spans[p[i]-k[i]*h, p[j]-k[j]*h] = (h+start, h+end)
            count += end-start+1

    def contains(p):
        h = k[axis]*p[axis]
        low, high = spans.get((p[i]-k[i]*h, p[j]-k[j]*h), (1, 0))
        return low <= h <= high

    def points():
        origin = [0, 0, 0]
        for key, (low, high) in spans.items():
            origin[i], origin[j] = key
            x, y, z = origin
            for h in range(low, high+1):
                yield x+h*k[0], y+h*k[1], z+h*k[2]

    return count, contains, points


def mask(n, M, poses):
    """Intersect all rows in O(n**3) arithmetic operations for an n+1 row table."""
    groups = {}
    for a in (0, n, *range(1, n)):
        q, t = poses[a]
        k = direction(q)
        groups.setdefault(k, []).append(interval(n, M, a, q, t, k))

    # Only the smallest family of intervals needs to enumerate its sites.
    families = []
    for k, tests in groups.items():
        family = sections(n, k, tests)
        if not family[0]:
            return set()
        families.append(family)
    families.sort(key=lambda row: row[0])
    points = families[0][2]
    if len(families) == 1:
        return set(points())
    remaining = [contains for _, contains, _ in families[1:]]
    return {p for p in points() if all(contains(p) for contains in remaining)}


def largest(points):
    """Largest 26-connected component, breaking ties by the smallest site."""
    left, best = set(points), set()
    while left:
        seed = left.pop()
        stack, component = [seed], {seed}
        while stack:
            x, y, z = stack.pop()
            for a, b, c in product((-1, 0, 1), repeat=3):
                neighbor = (x+a, y+b, z+c)
                if neighbor in left:
                    left.remove(neighbor)
                    component.add(neighbor)
                    stack.append(neighbor)
        if (len(component) > len(best) or
                (len(component) == len(best) and min(component) < min(best))):
            best = component
    return frozenset(best)


def carve(n, M, R, D, samples):
    """Return the largest component for this table, or the empty set on failure."""
    M = gap(M)
    poses = table(n, R, samples)
    D = tuple(D)
    if len(D) != n or not all(natural(d) for d in D):
        raise ValueError("expected n nonnegative integer slopes")
    if any(d < needed for d, needed in zip(D, slopes(n, poses))):
        return frozenset()
    return largest(mask(n, M, poses))


def passes(n, M, v, R, D, samples):
    """Whether this particular table witnesses the test for volume at least v."""
    if not isinstance(v, (int, F)):
        raise ValueError("expected a rational volume")
    points = carve(n, M, R, D, samples)
    return bool(points) and 8*len(points) >= v*n**3


def parent(n, R, samples):
    """Project a table at level 2n to one at level n."""
    poses = table(2*n, R, samples)
    return [(tuple(x//2 if abs(x) == 160*n else 2*(x//4)+1 for x in q),
             tuple(x//2 for x in t)) for q, t in poses[::2]]


def cube(n, M):
    """Samples of a sliding unit cube for positive integer M."""
    if not natural(M) or not M or not natural(n) or not n:
        raise ValueError("expected positive integers")
    return [((80*n, 1, 1, 1), (min((M+2)*i, n)-n, max((M+2)*i-n, 0), 0))
            for i in range(n+1)]


if __name__ == "__main__":
    for n in (4, 8, 16, 32):
        poses = cube(n, 4)
        points = carve(n, 4, 5, [6]*n, poses)
        print(f"n = {n}, {len(points)} sites, table bound {F(8*len(points), n**3)}")

"""Exact samples of the section estimates in EDGE_CLAMP.md.

The coordinates are (s,t,X) with f = -s and g = t. The first cones
have plane boundaries. The last one has infinitely many supporting
planes and the best height is attained only on X = 0.
"""

from fractions import Fraction as Q
from itertools import product


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def scale(c, a):
    return tuple(c * x for x in a)


def diff(a, b):
    return tuple(x - y for x, y in zip(a, b))


def move(h, d, radius, cutoff):
    s = h[0]
    factor = max(Q(0), 1 - radius * cutoff / s) if s else Q(0)
    return tuple(factor * x + radius * cutoff * y for x, y in zip(h, d))


def area2(a, b, c):
    # In the section plane with coordinates t,X.
    _, x, y = diff(a, b)
    _, u, v = diff(a, c)
    return abs(x * v - y * u)


def tests():
    one = Q(1)
    grid = tuple(Q(i, 8) for i in range(9))
    eta = Q(1, 16)
    count = regions = errors = 0
    for alpha, beta in [(0, 0), (Q(1, 3), Q(1, 2)), (Q(3, 4), 0), (None, 1)]:
        if alpha is None:
            # t <= 1 - X^2, t >= 0, t >= X - 1.
            d = (one, 1 - eta**2, eta)
            last = upper = one
            walls = [(2, -1, -2)] + [(1 + u**2, -1, -2 * u) for u in grid]
        else:
            # X - 1 <= t <= beta + alpha*X, t >= 0.
            last = (one + beta) / (1 - alpha)
            upper = last - 1
            d = (one, upper, last)
            walls = [(beta, -1, alpha)]
        walls += [(1, 1, -1), (0, 0, 1)]
        samples = []
        for u, v in product(grid, repeat=2):
            x = last * u
            top = beta + alpha * x if alpha is not None else 1 - x**2
            floor = max(Q(0), x - 1)
            t = v * top + (1 - v) * floor
            samples.append((one, t, x))
        assert d[2] > 0 and upper - d[1] <= eta * d[2]
        for p in samples + [d]:
            assert all(dot(n, p) >= 0 for n in walls)
        for radius in (Q(1, 64), Q(1, 16)):
            for s in (0, radius / 2, radius, 2 * radius, Q(3, 2), 2):
                cutoff = min(one, 2 - s)
                for k, p in enumerate(samples):
                    a = scale(s, p)
                    b = move(a, d, radius, cutoff)
                    # Use an unrelated old point on the threshold layer
                    # when the starting level is too small.
                    witness = a if s >= radius else scale(radius, samples[-k - 1])
                    assert b[0] == witness[0]
                    assert b[2] >= radius * cutoff * d[2]
                    assert all(dot(n, b) >= 0 for n in walls)
                    assert b[1] >= witness[1] - radius * cutoff * eta * d[2]
                    for skew in (Q(-1, 1000), Q(1, 4096)):
                        # Two nearby unit orthogonal forms in a rotated plane.
                        c = (1 - skew**2) / (1 + skew**2)
                        l = 2 * skew / (1 + skew**2)
                        f, g = (-c, 0, l), (0, 1, 0)
                        e = radius * cutoff * eta * d[2] + abs(l * (b[2] - witness[2]))
                        u, v = dot(f, witness), dot(g, witness)
                        # Place the offsets to make each alternative essential.
                        for i, j in [(0, 1), (1, 0), (0, 0)]:
                            left, right = u + i, v + j
                            assert dot(f, b) + e >= left or dot(g, b) + e >= right
                            count += 1
                            if dot(f, b) < left and dot(g, b) < right:
                                errors += 1
                    if s > radius:
                        tri = [a, scale(s, samples[8]), scale(s, samples[45])]
                        before = area2(*tri)
                        after = area2(*(move(h, d, radius, cutoff) for h in tri))
                        assert after == before * (1 - radius * cutoff / s)**2
                        assert (before - after) * s <= 2 * radius * before
                        regions += int(before > 0)
    assert errors and regions
    print(f"Passed {count} translated clauses and {regions} nondegenerate sections.")
    print(f"{errors} clauses need a positive tolerance at the test offsets.")


if __name__ == "__main__":
    tests()

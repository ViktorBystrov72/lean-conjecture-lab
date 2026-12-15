"""Exact section checks for VALLEY_FLUX.md, with quadratic chart cost."""

from fractions import Fraction as F
from itertools import product


def integrate(a, b, fn):
    """All uses are on polynomial pieces of degree at most three."""
    return (b - a) * (fn(a) + 4 * fn((a + b) / 2) + fn(b)) / 6


def interpolate(x, y, v, w, s):
    return y + (w - y) * (s - x) / (v - x)


def curve(xs, ys, rho):
    # Integrate Z' directly from the chosen two slopes, on each edge.
    data = []
    z = F(0)
    for a, b, f, g in zip(xs, xs[1:], ys, ys[1:]):
        m = (g - f) / (b - a)

        def depth(x, a=a, f=f, m=m, z=z):
            h = x - a
            xy = f + m * h / 2
            xx = a + h / 2
            return z - h * ((xx - rho * xy) + (rho * xx + xy) * m)

        data.append((a, b, f, g, depth))
        z = depth(b)
    return data


def component(edges, c):
    # Keep the part connected to the marked minimum, including the
    # convention that a peak *equal* to the level splits the interval.
    first = last = len(edges) // 2
    while first > 0 and edges[first - 1][3] < c:
        first -= 1
    while last < len(edges) and edges[last][2] < c:
        last += 1
    return edges[first:last]


def horizontal(edges, c):
    levels = sorted({F(0), c} | {f for _, _, f, _, _ in edges if f < c})
    count = 0
    result = F(0)
    for low, high in zip(levels, levels[1:]):
        mid = (low + high) / 2
        pieces = [e for e in edges if min(e[2:4]) < mid < max(e[2:4])]
        assert len(pieces) % 2 == 0
        count = max(count, len(pieces) // 2)

        def jump(y):
            total = F(0)
            for i, (a, b, f, g, depth) in enumerate(pieces):
                x = interpolate(f, a, g, b, y)
                total += (1 if i % 2 else -1) * (depth(x) + x**2 / 2)
            return total

        result += integrate(low, high, jump)
    return result, count


def moments(edges, c):
    area = square = F(0)
    for a, b, f, g, _ in edges:
        length = b - a
        if max(f, g) >= c:
            length *= (c - min(f, g)) / abs(f - g)
        u, v = max(c - f, 0), max(c - g, 0)
        area += length * (u + v) / 2
        square += length * (u * u + u * v + v * v) / 6
    return area, square


def sections():
    xs = list(map(F, range(-5, 6)))
    examples = maximum = jumps = 0
    for u, v, w in product((1, 2, 4), repeat=3):
        ys = [F(z, 32) for z in (7, v, w, v, u, 0, v, w, u, w, 6)]
        for rho in (F(1, 2), F(1), F(5, 3)):
            data = curve(xs, ys, rho)
            previous = None
            for i in range(1, 49):
                c = F(i, 256)
                edges = component(data, c)
                flux, n = horizontal(edges, c)
                area, square = moments(edges, c)
                assert flux == rho * (c * area - 3 * square)
                if previous:
                    size, old_f, old_g = previous
                    assert square >= old_g + old_f / 256
                    jumps += len(edges) > size
                previous = len(edges), area, square
                examples += 1
                maximum = max(maximum, n)
    assert maximum >= 3 and jumps
    print(f"{examples} sections, up to {maximum} intervals in one slice, "
          f"{jumps} component expansions")


def segment_checks():
    count = 0
    for m, d, u, b in product(range(-3, 4), range(-4, 5), (0, 1, 2), range(1, 10)):
        # Unit height interval, affine probability density with left value u.
        def density(y):
            return u + 2 * (1 - u) * y

        def moment(y):
            return density(y) * (m * y + d)

        c = F(b, 10)
        flux = integrate(F(0), c, moment)
        mass = integrate(F(0), c, density)
        total = integrate(F(0), F(1), moment)
        loss = F(0)
        if m > 0:
            loss = integrate(F(0), c, lambda y: density(y) *
                             integrate(c, F(1), lambda z: density(z) * m * (z - y)))
        assert flux + loss >= mass * total
        assert (flux + loss == mass * total) == (m >= 0)
        count += 1
    print(f"{count} affine segment distributions and cuts")


if __name__ == "__main__":
    sections()
    segment_checks()

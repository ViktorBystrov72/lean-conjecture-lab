"""Exact rotation-cell traversal of the rational double-screw motion.

For each piece of a quaternion segment one leading coordinate is fixed.
Ratios to that coordinate are monotone, with exact rational times at
grid boundaries. Verify both endpoints of every piece in its chosen
closed cell. The material and slab certificate is external to this test.
"""

import argparse
from fractions import Fraction
from pathlib import Path

TRANSFER_KNOT = 3600


def read_knots(path: Path):
    rows = []
    for line in path.read_text().splitlines():
        parts = line.split()
        if len(parts) != 7:
            raise ValueError("expected seven integers per knot")
        rows.append(tuple(int(value) for value in parts))
    return rows


def cell_of(quaternion, m: int):
    """The rotation cell that contains the direction of the quaternion."""
    norm = max(abs(value) for value in quaternion)
    if norm == 0:
        raise ValueError("degenerate quaternion")
    axis = max(range(4), key=lambda k: (abs(quaternion[k]), -k))
    sign = 1 if quaternion[axis] > 0 else -1
    scale = Fraction(m, norm)
    centre = [0, 0, 0, 0]
    centre[axis] = sign * m
    for k in range(4):
        if k == axis:
            continue
        point = scale * quaternion[k]
        index = (point + m) // 2
        index = max(0, min(m - 1, index))
        centre[k] = 2 * index + 1 - m
    return axis, tuple(centre)


def matrix(centre):
    """The rotation matrix of a cell centre, as exact fractions."""
    a, b, c, d = centre
    norm = a * a + b * b + c * c + d * d
    return [
        [Fraction(a * a + b * b - c * c - d * d, norm),
         Fraction(2 * (b * c - a * d), norm),
         Fraction(2 * (b * d + a * c), norm)],
        [Fraction(2 * (b * c + a * d), norm),
         Fraction(a * a - b * b + c * c - d * d, norm),
         Fraction(2 * (c * d - a * b), norm)],
        [Fraction(2 * (b * d - a * c), norm),
         Fraction(2 * (c * d + a * b), norm),
         Fraction(a * a - b * b - c * c + d * d, norm)],
    ]


def distance(first, second):
    """The maximum entry distance of two rotation matrices."""
    return max(abs(first[i][j] - second[i][j])
               for i in range(3) for j in range(3))


def intervals(cell):
    axis, centre = cell
    spans = []
    for k in range(4):
        radius = 0 if k == axis else 1
        spans.append((centre[k] - radius, centre[k] + radius))
    return spans


def touches(first, second) -> bool:
    """The meeting test of REMOTE_GRID.md, with a common sign on one cell."""
    spans_first = intervals(first)
    spans_second = intervals(second)
    for sign in (1, -1):
        ok = True
        for k in range(4):
            low, high = spans_first[k]
            other_low, other_high = spans_second[k]
            if sign == -1:
                other_low, other_high = -other_high, -other_low
            if not (low <= other_high and other_low <= high):
                ok = False
                break
        if ok:
            return True
    return False


def point(a, d, t):
    """Integer representative of a + t*d, with positive common scale."""
    return tuple(x * t.denominator + y * t.numerator for x, y in zip(a, d))


def contains(cell, q, m):
    size = max(map(abs, q))
    return size > 0 and all(lo * size <= m * x <= hi * size
                            for (lo, hi), x in zip(intervals(cell), q))


def pieces(a, b, m):
    """One cell per nonempty open piece, including both ends by closure."""
    d = tuple(y - x for x, y in zip(a, b))
    if sum(x*y for x, y in zip(a, b)) <= 0:
        raise ValueError("expected a short quaternion segment")
    changes = {Fraction(0), Fraction(1)}
    for i in range(4):
        for k in range(i):
            for sign in (-1, 1):
                slope = d[i] - sign*d[k]
                if slope:
                    time = Fraction(sign*a[k] - a[i], slope)
                    if 0 < time < 1:
                        changes.add(time)
    times = sorted(changes)
    for u, v in zip(times, times[1:]):
        mid = point(a, d, (u + v) / 2)
        lead = max(range(4), key=lambda i: abs(mid[i]))
        sign = 1 if mid[lead] > 0 else -1
        start, end = point(a, d, u), point(a, d, v)
        cuts = {u, v}
        for k in range(4):
            if k == lead:
                continue
            # The nonleading coordinates have faces at even integers.
            low, high = sorted((m*q[k]) // (2*abs(q[lead])) for q in (start, end))
            for g in range(2*low + 2, 2*high + 1, 2):
                slope = m*d[k] - g*sign*d[lead]
                if slope:
                    time = Fraction(g*sign*a[lead] - m*a[k], slope)
                    if u < time < v:
                        cuts.add(time)
        cuts = sorted(cuts)
        for left, right in zip(cuts, cuts[1:]):
            cell = cell_of(point(a, d, (left + right) / 2), m)
            if not all(contains(cell, point(a, d, t), m) for t in (left, right)):
                raise ValueError("piece leaves its chosen cell")
            yield cell


def walk(knots, n: int):
    """Consecutive equal cells are merged only within a single label."""
    if n < 1 or len(knots) != 7305 or knots[0][3:] != (2**40, 0, 0, 0):
        raise ValueError("expected the published double-screw knot file and a positive level")
    m = 80 * n
    cells, labels = [], []

    def push(cell, label):
        if not cells or cell != cells[-1] or label != labels[-1]:
            if cells and not touches(cells[-1], cell):
                raise ValueError("nonadjacent rotation cells")
            cells.append(cell)
            labels.append(label)

    for i, (p, q) in enumerate(zip(knots, knots[1:])):
        label = int(i >= TRANSFER_KNOT)
        a, b = p[3:], q[3:]
        push(cell_of(a, m), label)
        for cell in pieces(a, b, m):
            push(cell, label)
        push(cell_of(b, m), label)
    if not contains(cells[0], knots[0][3:], m) or not contains(cells[-1], knots[-1][3:], m):
        raise ValueError("missing endpoint")
    return cells, labels


def length_interval(rotations):
    """Outward rational bounds without forming a huge common denominator."""
    unit = 10**18
    lower = upper = 0
    for p, q in zip(rotations, rotations[1:]):
        step = distance(p, q) * unit
        lower += step.numerator // step.denominator
        upper += -(-step.numerator // step.denominator)
    return Fraction(lower, unit), Fraction(upper, unit)


def budget(knots, n: int):
    cells, labels = walk(knots, n)
    crossings = sum(1 for a, b in zip(cells, cells[1:]) if not touches(a, b))
    rotations = [matrix(cell[1]) for cell in cells]
    _, length = length_interval(rotations)
    transfers = sum(1 for a, b in zip(labels, labels[1:]) if a != b)
    return len(cells), crossings, transfers, length


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("knots", type=Path)
    parser.add_argument("--levels", type=int, nargs="*", default=[4, 8, 16, 32, 64])
    arguments = parser.parse_args()
    knots = read_knots(arguments.knots)
    print(f"knots {len(knots)}")
    for n in arguments.levels:
        cells, crossings, transfers, length = budget(knots, n)
        print(f"level {n:6d} vertices {cells:8d} breaks {crossings:6d} "
              f"transfers {transfers} length_bound {length}")


if __name__ == "__main__":
    main()

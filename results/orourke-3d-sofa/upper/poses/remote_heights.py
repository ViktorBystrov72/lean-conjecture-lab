"""Integer height codes and the finite sum in REMOTE_HEIGHTS.md.

Pass faces=True to use the shorter 12-chart code in REMOTE_FACES.md.

The coefficient formula counts every height code, including repetitions of
the same material set. This is an asymptotic construction. Even for n = 1
the direct witness in remote_grid.py is much cheaper than the sum.
"""

from itertools import product
from typing import NamedTuple

from remote_grid import find_walk, sites, small_witness


class Chart(NamedTuple):
    direction: tuple
    height_axis: int
    base_axes: tuple
    rows: range
    columns: range

    def coordinates(self, p):
        height = p[self.height_axis] * self.direction[self.height_axis]
        return (height, *(p[j] - self.direction[j]*height for j in self.base_axes))

    def snake(self):
        """A path through the rectangle with unit steps between neighbors."""
        for i, a in enumerate(self.rows):
            for b in self.columns if i % 2 == 0 else reversed(self.columns):
                yield a, b


def charts(n, *, faces=False):
    if n < 1:
        raise ValueError("positive grid size required")
    for k in product((-1, 0, 1), repeat=3):
        if not any(k) or (faces and sum(map(abs, k)) != 2):
            continue
        h = next(i for i in (1, 2, 0) if k[i])
        base = tuple(j for j in range(3) if j != h)
        sizes = (6*n, n, n)
        intervals = []
        for j in base:
            offset = -k[j]*k[h]*(sizes[h]-1)
            intervals.append(range(min(0, offset), sizes[j] + max(0, offset)))
        yield Chart(k, h, base, *intervals)


def code_count(n, *, faces=False):
    if n < 1:
        raise ValueError("positive grid size required")
    if faces:
        size = 104*n*n-32*n
        return (n+1)**12 * min(n+1, 11)**(size-12)
    return (39*n+1)**26 * 7**(242*n*n-104*n-18)


def height_map(chart, points, slope=3):
    """Maximal height above each site of the rectangular base.

    A pair of one-dimensional passes along each axis propagates the
    envelope with the specified cost per step. Missing columns start at -infinity.
    """
    a, b = chart.rows, chart.columns
    values = {}
    for p in points:
        h, x, y = chart.coordinates(p)
        values[x, y] = max(values.get((x, y), h), h)
    for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
        for x in reversed(a) if dx < 0 else a:
            for y in reversed(b) if dy < 0 else b:
                u = values.get((x-dx, y-dy))
                if u is not None:
                    values[x, y] = max(values.get((x, y), u-slope), u-slope)
    return values


def digit_range(n, chart, old, faces):
    """Smallest symbol and radix. Clipped face heights need only n+1 values."""
    if faces:
        if old is None or n <= 10:
            return (-1 if chart.direction[chart.height_axis] > 0 else -n), n+1
        return old-5, 11
    return (-33*n, 39*n+1) if old is None else (old-3, 7)


def encode(n, points, *, faces=False):
    """Canonical code of a nonempty set. Decoding returns its cone hull."""
    pts = set(points)
    if not pts or not pts.issubset(set(sites(n))):
        raise ValueError("expected a nonempty subset of the material grid")
    digits = []
    for chart in charts(n, faces=faces):
        table = height_map(chart, pts, 5 if faces else 3)
        old = None
        for w in chart.snake():
            f = table[w]
            if faces:
                f = max(f, digit_range(n, chart, None, True)[0])
            start, base = digit_range(n, chart, old, faces)
            digit = f-start
            if not 0 <= digit < base:
                raise ArithmeticError("invalid height difference")
            digits.append((digit, base))
            old = f
    number = 0
    for digit, base in reversed(digits):
        number = base*number + digit
    return number


def decode(n, number, *, faces=False):
    """Each word is allowed. Only its induced mask matters in the sum."""
    if not 0 <= number < code_count(n, faces=faces):
        raise ValueError("height code out of range")
    result = set(sites(n))
    for chart in charts(n, faces=faces):
        table = {}
        old = None
        for w in chart.snake():
            start, base = digit_range(n, chart, old, faces)
            number, digit = divmod(number, base)
            old = start+digit
            table[w] = old
        keep = set()
        for p in result:
            h, x, y = chart.coordinates(p)
            if h <= table[x, y]:
                keep.add(p)
        result = keep
        if not result:
            return result
    return result


def components(points):
    left = set(points)
    while left:
        members = {left.pop()}
        stack = list(members)
        while stack:
            x, y, z = stack.pop()
            for d, e, f in product((-1, 0, 1), repeat=3):
                q = (x+d, y+e, z+f)
                if q in left:
                    left.remove(q)
                    members.add(q)
                    stack.append(q)
        yield members


def weight(n, number, accept, *, faces=False):
    """Sum the terms from a single code, grouping equal rooted components."""
    base = 1 + 6*n**3*code_count(n, faces=faces)
    return sum(len(s)*base**len(s) for s in components(decode(n, number, faces=faces)) if accept(s))


def leading_power(total, base):
    """Largest exponent with nonzero digit in a positive integer."""
    if total < 1 or base < 2:
        raise ValueError("invalid positive integer or base")
    power = 0
    while total >= base:
        total //= base
        power += 1
    return power


def arithmetic_coefficient(n, *, faces=False):
    """Literal finite sum, unsuitable for direct numerical evaluation."""
    words = code_count(n, faces=faces)
    base = 1 + 6*n**3*words
    def accept(points):
        return find_walk(n, points) is not None
    return leading_power(sum(weight(n, i, accept, faces=faces) for i in range(words)), base)


if __name__ == "__main__":
    for level in (1, 2, 3, 4):
        points, _ = small_witness(level)
        for faces in (False, True):
            word = encode(level, points, faces=faces)
            if decode(level, word, faces=faces) != points:
                raise ArithmeticError("small witness is not saturated")
            print(f"n = {level}, {len(points)} sites, {12 if faces else 26} directions, "
                  f"{(code_count(level, faces=faces)-1).bit_length()} bits in the code space")

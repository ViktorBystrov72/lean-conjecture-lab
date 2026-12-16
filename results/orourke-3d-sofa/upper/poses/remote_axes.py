"""Six coordinate shadows for the site graphs in REMOTE_FACES.md.

Every word selects an interval or the empty set on every coordinate line.
A point survives when all three intervals contain it. The canonical word
of a set records just its extrema, so the result can fill some gaps.
"""

from itertools import product
from math import isqrt

if __package__:
    from .remote_grid import small_witness
else:
    from remote_grid import small_witness


def shape(n):
    if not isinstance(n, int) or n < 1:
        raise ValueError("positive integer grid size required")
    return 6*n, n, n


def radix(d):
    return 1 + d*(d+1)//2


def code_count(n):
    x, y, z = shape(n)
    return radix(x)**(y*z) * radix(y)**(x*z) * radix(z)**(x*y)


def lines(dims):
    for i, d in enumerate(dims):
        a, b = (dims[j] for j in range(3) if i != j)
        for pair in product(range(a), range(b)):
            yield i, d, pair


def encode(n, points):
    """An empty line has digit zero. Other digits are ordered by the upper end."""
    dims = shape(n)
    bounds = {}
    for p in points:
        if len(p) != 3 or any(not isinstance(t, int) or not 0 <= t < d
                              for t, d in zip(p, dims)):
            raise ValueError("invalid material site")
        p = tuple(p)
        for i, t in enumerate(p):
            key = (i, p[:i]+p[i+1:])
            lo, hi = bounds.get(key, (t, t))
            bounds[key] = min(lo, t), max(hi, t)
    word = 0
    for i, d, pair in lines(dims):
        word *= radix(d)
        if (i, pair) in bounds:
            lo, hi = bounds[i, pair]
            word += 1 + hi*(hi+1)//2 + lo
    return word


def decode(n, word):
    """The three line intervals need not be consistent for an arbitrary word."""
    dims = shape(n)
    if not isinstance(word, int) or not 0 <= word < code_count(n):
        raise ValueError("coordinate code out of range")
    bounds = {}
    for i, d, pair in reversed(list(lines(dims))):
        word, digit = divmod(word, radix(d))
        if digit:
            hi = (isqrt(8*(digit-1)+1)-1)//2
            lo = digit-1-hi*(hi+1)//2
            bounds[i, pair] = range(lo, hi+1)
    return {p for p in product(*(range(d) for d in dims))
            if all(t in bounds.get((i, p[:i]+p[i+1:]), ()) for i, t in enumerate(p))}


if __name__ == "__main__":
    for n in (1, 2, 3, 4):
        points, _ = small_witness(n)
        word = encode(n, points)
        if decode(n, word) != points:
            raise ArithmeticError("unexpected gap in witness")
        print(f"n = {n}, {len(points)} sites, {(code_count(n)-1).bit_length()} bits")

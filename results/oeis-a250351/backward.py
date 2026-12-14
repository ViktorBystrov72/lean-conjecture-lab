"""Two more strips at infinity for the nine-block bound in OEIS A250351.

Run after spectrum.py --eight. The independent calculation below needs
only the height-four and height-five relations from that computation.
Every binary vector or polynomial uses bit zero for its first coordinate.
"""

from functools import lru_cache
from itertools import chain, product
import json
from pathlib import Path

from binaryproof import (
    COEFFICIENTS, REL, add, apply, check, compose, d, degree, elementary,
    identity, inverse, multiply, order, parity, part, prefix_rules, times,
    wrap, wrap_odd,
)
from spectrum import DEGREES, divide, factors


# Inverse transition (z -> x) on the six channels. Each row is a mask of
# output channels. G[input bit, output bit] acts on row vectors.
G = {
    (0, 0): (16, 19, 51, 11, 19, 56),
    (0, 1): (1, 36, 34, 14, 7, 7),
    (1, 0): (0, 17, 17, 54, 1, 7),
    (1, 1): (16, 2, 34, 44, 18, 62),
}


def channels(f):
    # Four slots before the last bit. Three of the four stay in the window.
    c, b = part(f, 4, 0), part(f, 4, 1)
    return [multiply(c, elementary(4, j)) for j in range(4)] + [
        b, multiply(b, elementary(4, 1))
    ]


def check_gate():
    # c is arbitrary and b = D h. Take c and h in turn equal to 1 and z.
    for u in (0, 8):
        for f in ({u}, multiply({16 + u}, d(4))):
            before = channels(f)
            after = channels(inverse(5, f))
            for i, out in product(range(8), range(2)):
                value = 0
                for bit in (0, 1):
                    mask = sum(1 << j for j, v in enumerate(before) if i + 8*bit in v)
                    value ^= apply(mask, G[bit, out])
                expected = sum(1 << j for j, v in enumerate(after) if 2*i + out in v)
                check(value == expected, "local inverse transition")


def prefix():
    pairs, _ = prefix_rules()
    result = []
    for bit in (0, 1):
        p = [0] * 24
        for j in range(8):
            p[j] = 1 << (8 + 8*bit + j)
            for first in (0, 1):
                p[8 + 8*first + j] = pairs[first + 2*bit][j]
        result.append(tuple(p))
    return tuple(result)


P = prefix()


def processed(out):
    # Sum of transposed channel transitions tensored with the prefix.
    def block(bit, i, j):
        return sum(P[bit][j] << (24*v) for v in range(6)
                   if G[bit, out][v] >> i & 1)

    return tuple(block(0, i, j) ^ block(1, i, j)
                 for i in range(6) for j in range(24))


L = (processed(0), processed(1))


def bridge(mode):
    end = 1 << 4 if mode == 2 else (1 << 8) | (18 << 16)
    return tuple(((end >> j) & 1) << i for i in range(6) for j in range(24))


def start(y):
    return tuple(1 << (24*4*y + j) for j in range(24))


def begin(mode, special=False):
    if mode == 0:
        return (add(compose(start(0), L[1]), compose(start(1), L[0])),)

    def fixed(y, first, second):
        a = compose(start(y), first)
        if special:  # s = 1. The second position is already in P.
            return compose(compose(a, bridge(mode)), P[second])
        return compose(a, L[second])

    free = add(*L)
    v = add(fixed(0, free, 1), fixed(1, free, 0))
    if mode == 1:
        return (v,)
    w = add(fixed(0, L[1], 1), fixed(1, L[1], 0))
    return v, add(w, fixed(0, free, 0))


def middle(mode, a):
    n = len(a[0])
    if mode == 2:
        return identity(n), (0,) * n
    return (a[0] if mode == 1 else identity(n),)


def step(a, x, b):
    if len(x) == 2:
        return wrap_odd(a, x, b)
    return (wrap(a, x[0], b),)


def transpose(a, n):
    return tuple(sum(1 << i for i, row in enumerate(a) if row >> j & 1)
                 for j in range(n))


def pack(matrices, n):
    return int.from_bytes(b"".join(x.to_bytes(n//8, "little") for x in chain(*matrices)),
                          "little")


def reduce_vector(basis, v, index):
    relation = 1 << index
    while v:
        j = degree(v)
        if j not in basis:
            basis[j] = v, relation
            return 0
        w, a = basis[j]
        v ^= w
        relation ^= a
    return relation


def orbit(x, a, b):
    vectors, basis = [], {}
    while True:
        relation = reduce_vector(basis, pack(x, len(b[0])), len(vectors))
        if relation:
            return relation, vectors
        vectors.append(x)
        x = step(a, x, b)


def matrix_grid(mode, left, outer):
    """Return the two relations, the scalar grid and the special row."""
    p, rows = outer
    a = P if left else L
    q, cols = orbit(middle(mode, a), a, a)
    n = len(a[0])
    v = bridge(mode)
    packed = [pack(c[::-1], n) for c in cols]

    def read(matrices):
        # Trace of the product. In mode 2 pair the opposite components.
        u = pack([transpose(m, n) for m in matrices], n)
        return sum(parity(u & x) << i for i, x in enumerate(packed))

    g = [read([compose(o, v) if left else compose(v, o) for o in r]) for r in rows]
    extra = read(begin(mode, True)) if left and mode else 0
    return p, q, g, extra


def check_small(mode, left, grid):
    """Compare the folded coefficients with the fractions in coefficients.json."""
    data = json.loads(Path(__file__).with_name("coefficients.json").read_text())
    _, _, g, extra = grid
    for k in range(5 if mode == 2 else 4, 9, 2):
        column = data["columns"][str(k)]
        p, q = column["P"], column["Q"]
        check(q[-1] % 2, "even leading coefficient")
        bits = []
        for j in range(7*k):
            a = p[len(q)-1-j] if 0 <= len(q)-1-j < len(p) else 0
            bits.append((a + sum(q[-1-i]*bits[j-i]
                                 for i in range(1, min(j+1, len(q))))) % 2)
        for s in range(1, k):
            i, j = s - (1 if mode == 0 else 2), k-1-s
            if (i <= j) != left:
                continue
            row, r = (extra, (k-3)//2) if i < 0 else (g[min(i, j)], abs(i-j)//2)
            ell = 5*k - (6, 7, 5)[mode] + 2*s
            check(row >> r & 1 == bits[ell], f"folded coefficient at k={k}, s={s}")


# The pole is z = beta/alpha. Use the tensor basis alpha^i beta^j to
# compute its minimal polynomial before switching to a power basis in z.
def pole():
    a = factors(REL[5], DEGREES[5])[27]
    b = factors(REL[4], DEGREES[4])[26]
    u, v, basis = 1, 1, {}
    for j in range(703):
        x = sum(v << (26*i) for i in range(27) if u >> i & 1)
        relation = reduce_vector(basis, x, j)
        if relation:
            check(j == 702, "unexpected degree of the pole")
            return relation
        u = (u ^ (a if u & 1 else 0)) >> 1
        v = divide(v << 1, b)[1]
    raise ArithmeticError("missing pole relation")


MOD = pole()


def field_inverse(a):
    check(a != 0, "division by zero")
    b, x, y = MOD, 1, 0
    while a != 1:
        if degree(a) < degree(b):
            a, b, x, y = b, a, y, x
        i = degree(a) - degree(b)
        a ^= b << i
        x ^= y << i
    return x


def mul(a, b):
    if a > b:
        a, b = b, a
    return divide(times(a, b), MOD)[1]


@lru_cache(None)
def power(i):
    return divide(1 << i, MOD)[1] if i >= 0 else field_inverse(power(-i))


# Polynomials in the backward shift T, with coefficients in F_(2^702).
def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def add_multiple(a, b, shift, scale):
    if not b or not scale:
        return
    a.extend([0] * (len(b) + shift - len(a)))
    for i, coefficient in enumerate(b):
        if coefficient:
            a[shift+i] ^= mul(scale, coefficient)
    trim(a)


def binary(f):
    return [f >> j & 1 for j in range(degree(f)+1)]


def reciprocal(f):
    return int(bin(f)[2:][::-1], 2)


def reduce_shift(a, p):
    b = binary(reciprocal(p))
    while len(a) >= len(b):
        add_multiple(a, b, len(a)-len(b), a[-1])
    return a


def inverse_shift(a, p):
    b, x, y = binary(reciprocal(p)), [1], []
    while len(a) != 1:
        check(a, "singular endpoint denominator")
        if len(a) < len(b):
            a, b, x, y = b, a, y, x
        shift = len(a)-len(b)
        scale = mul(a[-1], field_inverse(b[-1]))
        add_multiple(a, b, shift, scale)
        add_multiple(x, y, shift, scale)
    u = field_inverse(a[0])
    return reduce_shift([mul(v, u) for v in x], p)


def back(v, p):
    return [apply(p >> 1, v)] + v[:-1]


def act(a, v, p):
    y = [0] * len(v)
    for c in a:
        if c:
            y = [b ^ mul(c, x) for b, x in zip(y, v)]
        v = back(v, p)
    return y


def endpoint(p, q, g, step_size, shift, skip=False):
    """Evaluate z^shift sum_r z^(step_size*r) g(u-r,r) for a basis in u.

    Extend the first index using its invertible part. Use the full second
    relation, including the transient at the start of that index.
    """
    a = order(p)
    p >>= a
    n, d = degree(p), degree(q)
    if not n:
        return []
    g = list(g[a:])
    check(len(g) == n, "endpoint dimension")
    for _ in range(a):
        g = back(g, p)
    # Multiply the series in the second index by the reciprocal of q.
    rev = reciprocal(q)
    first = [times(row, rev) & ((1 << d)-1) for row in g]
    numerator = [0] * n
    for r in range(d):
        z = power(shift + step_size*r)
        for i, row in enumerate(first):
            if row >> r & 1:
                numerator[i] ^= z
        first = back(first, p)
    denom = [power(step_size*i) if b else 0 for i, b in enumerate(binary(rev))]
    denom = reduce_shift(denom, p)
    inv = inverse_shift(denom.copy(), p)
    value = act(inv, numerator, p)
    check(act(denom, value, p) == numerator, "endpoint equation")
    if skip:
        value = [x ^ (power(shift) if row & 1 else 0) for x, row in zip(value, g)]
    return value


def evaluate(mode):
    outer = orbit(begin(mode), P, L)
    left = matrix_grid(mode, True, outer)
    right = matrix_grid(mode, False, outer)
    check_small(mode, True, left)
    check_small(mode, False, right)
    p, q, g, special = left
    _, h, f, _ = right
    print(f"Mode {mode}, orbit lengths {degree(p)}, {degree(q)}, {degree(h)}.", flush=True)
    # The two sides have the same outer orbit. Skip the repeated centre.
    a = endpoint(p, q, g, 2, (12, 13, 10)[mode])
    b = endpoint(p, h, f, -2, (12, 11, 10)[mode], mode != 1)
    six = [x ^ y for x, y in zip(a, b)]

    shift = (9, 8, 6)[mode]
    five = endpoint(q, p, transpose(g, degree(q)), -2, shift)
    if five and mode:
        extra = [power(shift+2) if special >> j & 1 else 0
                 for j in range(order(q), degree(q))]
        for _ in range(order(q)):
            extra = back(extra, q >> order(q))
        five = [x ^ y for x, y in zip(five, extra)]
    return six, [mul(v, v) for v in five]


def rank(vectors):
    basis = {}
    for i, v in enumerate(vectors):
        reduce_vector(basis, v, i)
    return len(basis)


def check_backward():
    check_gate()
    (a, b), (c, d1), (e, f) = map(evaluate, range(3))
    check(not b and len(a) == 108 and len(f) == 2, "invertible dimensions")
    for bits in COEFFICIENTS:
        k = sum(int(b) << (8-2*j) for j, b in enumerate(bits))
        space = [mul(k, x) for x in c] + d1
        full = space + [mul(k, x) for x in a]
        check((rank(space), rank(full)) == (44, 152), f"even rank at {bits}")
    space = [mul((1 << 4) | (1 << 6), x) for x in e]
    check((rank(space), rank(space + f)) == (44, 46), "odd rank")
    print("Verified both rank increments for the nine-block bound.")


if __name__ == "__main__":
    check_backward()

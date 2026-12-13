"""Finite binary identities for the column lower bounds in OEIS A250351.

All matrices are over F_2. Each integer is one row, with column 0 in its
least significant bit. See the appendix of A250351.pdf for the proof that
the identities below cover every width.
"""

from functools import lru_cache
from itertools import combinations, product


# Entries of (c_0,c_1,c_2), in that order, indexed by (k/2) mod 7.
COEFFICIENTS = ("010", "011", "100", "001", "111", "101", "110")


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def apply(row, matrix):
    result = 0
    while row:
        bit = row & -row
        result ^= matrix[bit.bit_length() - 1]
        row ^= bit
    return result


def compose(left, right):
    return tuple(apply(row, right) for row in left)


def add(x, y):
    return tuple(a ^ b for a, b in zip(x, y))


def identity(n):
    return tuple(1 << i for i in range(n))


# Forward counts. A state has one pair (a,b) of elementary symmetric
# degrees per row. The prefix request a moves left, the suffix b moves right.
def local(p, q, active):
    for right, left in product(range(4), repeat=2):
        if right & p:
            continue
        for take in range(active + 1):
            a = right + p - take
            b = left - (active - take)
            if a >= 0 and b >= 0 and not b & q:
                yield a + 4 * left, right + 4 * (b + q)


@lru_cache(maxsize=None)
def masks(rows, i):
    """The 16 subsets of the state space selected by the ith digit."""
    stride = 16 ** i
    block = (1 << stride) - 1
    for j in range(i + 1, rows):
        for shift in (1, 2, 4, 8):
            block |= block << (shift * 16 ** j)
    return tuple(block << (c * stride) for c in range(16))


def step(x, rows, active, transpose=False, mark=False):
    """Multiply a bit vector by one column matrix without forming the matrix."""
    incoming = [x] * 3
    for i in range(rows):
        mask = masks(rows, i)
        outgoing = [0] * 3
        for p, value in enumerate(incoming):
            for q in range(3):
                for a, b in local(p, q, int(i < active)):
                    if transpose:
                        a, b = b, a
                    delta = (b - a) * 16 ** i
                    part = value & mask[a]
                    outgoing[q] ^= part << delta if delta >= 0 else part >> -delta
        # Prefix degree p in the next row admits suffix degrees 0,...,2-p.
        a, b, c = outgoing
        incoming = [a ^ b ^ c, a ^ b, a]
    return incoming[int(mark)]


def check_forward():
    v = 1
    for n in range(7):
        check(step(step(v, 1, 0), 1, 0) == v, "one row, two empty cells")
        for j, value in enumerate((v, step(v, 1, 0))):
            support = (0, 1, 2, 4) if (n+j) % 2 else (0, 4, 6)
            check(value & 1 == int(n in support), "one row, initial value")
        v = step(v, 1, 1)
    check(v == 0, "one row, seven active cells")

    v, derivative = 1, 0
    for i in range(43):
        # i active columns followed by j columns with the second row empty.
        u = v
        for j in range(7):
            if (i+j) % 2:
                if j >= 3 or (j == 2 and (i+j-1) % 14 == 12):
                    check(u & 1 == 0, "two rows, initial zero")
            u = step(u, 2, 1)
        check(u == 0, "two rows, seven terminal columns")
        if i % 2 and (i-1) % 14 in (0, 4):
            check(derivative & 1 == 1, "two rows and one extra position")
        derivative = step(derivative, 2, 2) ^ step(v, 2, 2, mark=True)
        v = step(v, 2, 2)
    check((v, derivative) == (step(1, 2, 2), step(1, 2, 2, mark=True)), "period 42")


# Backward moments. A set of masks represents the nonzero monomials of a
# polynomial in the commutative square-zero algebra over F_2.
def multiply(x, y):
    result = set()
    for a, b in product(x, y):
        if not a & b:
            result.symmetric_difference_update((a | b,))
    return result


def part(f, n, bits):
    """Fix the high bits, leaving n variables."""
    return {x & ((1 << n) - 1) for x in f if x >> n == bits}


def elementary(n, degree):
    return {sum(1 << i for i in t) for t in combinations(range(n), degree)}


def h(n):
    return {0} | elementary(n, 1)


def d(n):
    return elementary(n, 1) | elementary(n, 2)


def inverse(r, w):
    """Linear extension of the inverse on the conjugated stable image."""
    c, tail = part(w, r-1, 0), part(w, r-1, 1)
    b = c ^ multiply(h(r-1), tail)
    top = tail ^ multiply(h(r-1), multiply(d(r-1), c))
    a0 = multiply(h(r-2), part(top, r-2, 1))
    a1 = multiply(h(r-2), multiply(d(r-2), part(b, r-2, 1)))
    a = a0 | {x + (1 << (r-2)) for x in a1}
    return {2*x for x in a} | {2*x + 1 for x in b}


@lru_cache(maxsize=1)
def prefix_rules():
    # Two new slots just before the final slot. Three formal variables X
    # suffice to distinguish e_0(X),...,e_3(X).
    pairs = [[0]*8 for _ in range(4)]
    first = [[0]*4 for _ in range(2)]
    for y in (0, 1):
        f = {8 + 32*y, 16 + 32*y, 24 + 32*y}  # C in slots 4,5 times x_6^y
        for steps in (1, 2):
            f = inverse(6, f)
            for j in range(1 if steps == 1 else 4):
                g = multiply(elementary(5, j), f)
                for bits in range(1 << steps):
                    for tail in range(1 << (3-steps)):
                        fixed = part(g, 3+steps, tail)
                        mid = {x >> steps for x in fixed if x % (1 << steps) == bits}
                        for i in range(4):
                            basis = elementary(3, i)
                            if not mid & basis:
                                continue
                            check(basis <= mid, "nonsymmetric coefficient")
                            if steps == 1:
                                first[bits][tail] ^= 1 << (4*y + i)
                            else:
                                pairs[bits][4*tail+j] ^= 1 << (4*y + i)
    return pairs, first


def blocks(z, tail, odd=False):
    """Read a prefix of length t, then C pairs and a prescribed z-bit suffix."""
    pairs, first = prefix_rules()
    left, right = [], []
    for c in (0, 1):
        # Eight states 4*y+j. States 8..23 store one extra bit.
        # The initial and final states are 24 and 25.
        p = [0] * 26
        end = (1, 18)[c]  # V_2 = 1 + x_1 x_2
        for j in range(8):
            p[j] = 1 << (8+8*c+j)
            if not odd:
                p[j] |= ((end >> j) & 1) << 25
            for bit in (0, 1):
                p[8+8*bit+j] = pairs[bit+2*c][j]
        p[24] = p[4*tail] if z == 1 else first[c][tail]
        left.append(tuple(p))

        # Each pair may have bits 01, 10 or 11. The suffix is read low bit first.
        q = [0] * (3+z)
        q[0], q[1], q[2] = 1 << (c+1), c, 1
        if c == tail % 2:
            q[0] |= 1 << 3
        if z == 2 and c == tail >> 1:
            q[3] = 1 << 4
        right.append(tuple(q))
    # Odd widths stop at V_1 = x_1 without reading another bit.
    bridge = tuple(int(i == (4 if odd else 25)) for i in range(26))
    return left, right, bridge


def wrap(left, middle, right):
    """Add two reflected positions with complementary bits."""
    return add(compose(compose(left[0], middle), right[1]),
               compose(compose(left[1], middle), right[0]))


def check_even(z, free, longer):
    # First wrap the unmatched central part r times, then wrap m mixed pairs.
    # In one case a degree-20 relation takes the place of stabilization.
    limit = 20 if free and longer else (2 if free else 4)
    table = [[0]*16 for _ in range(limit)]
    for tail in range(1 << z):
        left, right, bridge = blocks(z, tail)
        side = left if longer else right
        middle = side[0] if free else identity(len(side[0]))
        history = []
        for r in range(limit):
            history.append(middle)
            y = compose(middle, bridge) if longer else compose(bridge, middle)
            for m in range(16):
                if m == 2:
                    saved = y
                v = apply(left[0][24] ^ left[1][24], y) if free else y[24]
                table[r][m] ^= (v >> (2+z)) & 1
                y = wrap(left, y, right)
            check(y == saved, "mixed period 14")
            middle = wrap(side, middle, side)
        if free and longer:
            for j in (2, 6, 7, 8, 10, 11, 14, 15, 16, 18):
                middle = add(middle, history[j])
            check(not any(middle), "central recurrence")
        elif free:
            check(middle == history[1], "central fixed point")
        else:
            check(not any(middle), "central nilpotence")

    for r, line in enumerate(table):
        for m, value in enumerate(line):
            i, j = (m + 2*r + free, m) if longer else (m, m + 2*r + free)
            t, k = i + free, i + j + free
            if not (1 <= t < k and z == 2 - t%2):
                continue
            offset = 2*t - 1 - free
            expected = int(offset in (0, 2))
            if offset in (k-1, k+1, k+3):
                expected = int(COEFFICIENTS[k//2 % 7][(offset-k+1)//2])
            check(value == expected, f"negative coefficient at k={k}, t={t}, free={free}")


def wrap_odd(left, pair, right):
    # The second matrix allows exactly one reflected pair 00.
    x, y = pair
    extra = compose(compose(left[0], x), right[0])
    return wrap(left, x, right), add(wrap(left, y, right), extra)


def check_odd(z, longer):
    limit = 7 if longer else 3
    table = [[0]*5 for _ in range(limit)]
    for tail in range(1 << z):
        left, right, bridge = blocks(z, tail, odd=True)
        side = left if longer else right
        size = len(side[0])
        middle = (identity(size), (0,)*size)
        for r in range(limit):
            if r == 5:
                start = middle
            outer = tuple(compose(a, bridge) if longer else compose(bridge, a)
                          for a in middle)
            for m in range(5):
                if m == 3:
                    saved = outer
                a, b = outer
                val = apply(left[1][24], a) ^ apply(left[0][24] ^ left[1][24], b)
                table[r][m] ^= (val >> (2+z)) & 1
                outer = wrap_odd(left, outer, right)
            check(outer == saved, "odd mixed period")
            middle = wrap_odd(side, middle, side)
        if longer:
            check(middle == start, "odd central period")
        else:
            check(not any(middle[0] + middle[1]), "odd central nilpotence")
    for r, line in enumerate(table):
        for m, value in enumerate(line):
            i, j = (m+2*r, m) if longer else (m, m+2*r)
            t, k = i+1, i+j+1
            if k >= 5 and t < k and z == 1 + t % 2:
                check(value == int(i-j in (0, 2)), f"odd coefficient at k={k}, t={t}")


# A fixed set of identities for the bound 5k - 799. A polynomial over F_2
# is an integer with the coefficient of z^j in bit j.
def polynomial(*powers):
    return sum(1 << j for j in powers)


def times(a, b):
    result = 0
    while a:
        bit = a & -a
        result ^= b << (bit.bit_length() - 1)
        a ^= bit
    return result


def order(p):
    return (p & -p).bit_length() - 1


def degree(p):
    return p.bit_length() - 1


def parity(x):
    if hasattr(int, "bit_count"):
        return x.bit_count() % 2
    return bin(x).count("1") % 2  # Python 3.9


REL = {
    1: polynomial(7),
    2: polynomial(1, 3, 4, 6, 7, 10),
    3: polynomial(6, 14, 22),
    4: polynomial(4, 12, 16, 18, 20, 22, 26, 28, 30, 34, 36, 38, 42, 50, 52, 54,
                  58, 60, 82),
    5: polynomial(33, 37, 49, 65, 69, 73, 81, 85, 89, 93, 97, 101, 105, 109, 133,
                  137, 141, 149, 157, 165),
}
D3 = polynomial(0, 2, 6, 10, 12, 24, 26, 30, 32, 36, 38, 40, 44, 46, 48, 52,
                54, 56, 60, 62, 66, 68)
D4 = polynomial(0, 88, 112, 128, 160, 192, 208, 216, 224, 232, 256, 264, 272, 296,
                320, 328, 344, 352, 376, 400, 408, 416, 488, 520, 536, 544, 568, 592, 624)
LAST = 3995
PRECISION = 112
MASK = (1 << PRECISION) - 1


def orbit(h, transpose):
    relation = REL[h - int(transpose)]
    size = degree(relation)
    current = 1
    vectors = []
    for _ in range(size):
        vectors.append(current)
        current = step(current, h, h - int(transpose), transpose)
    check(current == apply(relation ^ (1 << size), vectors), f"orbit at height {h}")
    return vectors


def extend(values, relation):
    n = degree(relation)
    rule = relation ^ (1 << n)
    while len(values) <= LAST + 1:
        values.append(apply(rule, values[-n:]))
    return values


def grid(h):
    """Scalar products of the left and right orbits at height h."""
    left = orbit(h, False)
    right = orbit(h, True)
    rows = [sum(parity(x & y) << i for i, y in enumerate(right)) for x in left]
    cols = [1 << j for j in range(len(right))]
    extend(rows, REL[h])
    extend(cols, REL[h-1])

    def entry(i, j):
        return parity(rows[i] & cols[j])
    return entry


def check_filter(h, entry, d):
    p, q = REL[h], REL[h-1]
    support = [i for i in range(degree(d)+1) if d >> i & 1]
    for i in range(order(p), degree(p)):
        for j in range(order(q), degree(q)):
            v = sum(entry(i + degree(d) - m, j + m) for m in support)
            check(v % 2 == 0, f"filter at height {h}")


def segment(entry, w, start, length):
    return sum(entry(i, w-i) << (i-start) for i in range(start, start+length))


def edge(entry, w, d, b):
    """First bits of z^(b-1) R_h / D_h at the end of a strip."""
    length = degree(d) + b - 1
    tail = segment(entry, w, w-length, length)
    dividend = times(d, tail) >> degree(d)
    quotient = 0
    for i in range(PRECISION):
        if dividend >> i & 1:
            quotient |= 1 << i
            dividend ^= d << i
    return quotient


def outside(value, rows):
    """Check whether a bit vector lies outside the span of the rows."""
    basis = {}
    for row in rows:
        while row:
            i = degree(row)
            if i not in basis:
                basis[i] = row
                break
            row ^= basis[i]
    while value and degree(value) in basis:
        value ^= basis[degree(value)]
    return bool(value)


def check_strips(grids):
    g2, g3, g4, g5 = grids
    check_filter(3, g3, D3)
    check_filter(4, g4, D4)
    # Both pieces of z^5 E satisfy the same order-78 recurrence in w.
    possible = [
        edge(g4, w, D4, 6) ^ (segment(g5, w, 0, PRECISION) << 5)
        for w in range(700, 700+78)
    ]
    for w in range(700, 700+168):
        # B is stored with the shift z^6. C needs no shift.
        B = segment(g2, w, w-6, 6) ^ (segment(g3, w, 0, PRECISION) << 6)
        C = edge(g3, w, D3, 1) ^ segment(g4, w, 0, PRECISION)
        if w % 2:
            A = polynomial(0, 1, 2, 4)
            J = polynomial(4, 6)
            bits = COEFFICIENTS[(w-1)//2 % 7]
            K = sum(int(b) << (8-2*j) for j, b in enumerate(bits))
        else:
            A, J, K = polynomial(0, 4, 6), 0, polynomial(4, 6)
        U = times(times(A, A), K) ^ (times(B, times(J, J)) >> 6)
        V = times(A, A) ^ times(J, C)
        target = times(times(B, B), U) ^ (times(A, times(V, V)) << 12)
        factor = times(A, U) << 7
        check(outside(target & MASK, [times(factor, x) & MASK for x in possible]),
              f"nonvanishing at w = {w % 168} modulo 168")


def window(k, grids):
    """Bits at indices -(5k-6),...,5(k+1)-1, in increasing order."""
    w, shift = k + 1, 5*k - 6
    if k % 2:
        negative = polynomial(shift - (4*k-2), shift - 4*k)
        positive = polynomial(0, 4, 6)
    else:
        start = shift - (3*k-3)
        negative = polynomial(start, start - 2)
        for j, bit in enumerate(COEFFICIENTS[k//2 % 7]):
            index = start - (k-1+2*j)
            if bit == "1" and index >= 0:
                negative ^= 1 << index
        positive = polynomial(0, 1, 2, 4)
    for j, entry in enumerate(grids, 1):
        positive ^= segment(entry, w, 0, w) << (j*w)
    return negative ^ (positive << shift)


def multiplier(x, size, target):
    """Partial Euclidean algorithm for z^size and x over F_2."""
    a, b = 1 << size, x
    u, v = 0, 1
    while degree(b) > size - target:
        shift = degree(a) - degree(b)
        a ^= b << shift
        u ^= v << shift
        if degree(a) < degree(b):
            a, b = b, a
            u, v = v, u
    return v


def check_range(grids):
    for k in range(6, LAST + 1):
        size = 10*k - 1
        target = 24*k // 5 + 1
        x = window(k, grids)
        v = multiplier(x, size, target)
        # Check the actual product independently of the Euclidean algorithm.
        r = times(v, x) & ((1 << size) - 1)
        check(0 <= degree(v) <= degree(r) <= size - target, f"binary witness at k={k}")
    print(f"Certified 5 L_k > 24 k for 6 <= k <= {LAST}.")


def check_binary(extended=False):
    check_forward()
    for z, free, longer in product((1, 2), (0, 1), (False, True)):
        check_even(z, free, longer)
    for z, longer in product((1, 2), (False, True)):
        check_odd(z, longer)
    grids = [grid(h) for h in range(2, 6)]
    check_strips(grids)
    if extended:
        check_range(grids)
    print("Binary identities for the lower bounds passed.")


if __name__ == "__main__":
    check_binary(extended=True)

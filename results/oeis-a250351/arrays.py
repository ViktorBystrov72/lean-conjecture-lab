"""Compute entries, row polynomials and columns of OEIS A250351."""

from argparse import ArgumentParser
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb, factorial


def block_weights(n):
    """Return m! [t^m] log(1 + t + t^2/2) for 1 <= m <= n."""
    c = [0, 1, 0]
    for m in range(3, n + 1):
        c.append(-(m - 1) * c[-1] - comb(m - 1, 2) * c[-2])
    return c[: n + 1]


def partition_count(n, k):
    """Evaluate the formula with positive parts, even below the row cutoff."""
    if n < 0 or k < 0:
        raise ValueError("n and k must be nonnegative")
    weights = block_weights(n)
    sizes = [bin(mask).count("1") for mask in range(1 << n)]

    @lru_cache(maxsize=None)
    def partitions(mask):
        if not mask:
            return 1
        first = mask & -mask
        rest = mask ^ first
        total = 0
        # The block containing the first position fixes a unique recursive split.
        extra = rest
        while True:
            block = first | extra
            span = block.bit_length() - first.bit_length()
            weight = weights[sizes[block]]
            if weight and span <= k:
                total += weight * (k + 1 - span) * partitions(rest ^ extra)
            if not extra:
                return total
            extra = (extra - 1) & rest

    result = partitions((1 << n) - 1)
    partitions.cache_clear()
    return result


def _boundary(n):
    """Return 4^(n-1) H_(n-1) at a=0. Keys are powers of a, z and v."""
    # Terms of 4 f(a) f(z-a), given as (power of a, power of z, coefficient).
    factors = (
        (0, 0, 4), (0, 1, 4), (0, 2, 2), (1, 2, 2),
        (2, 1, -2), (2, 2, 1), (3, 1, -2), (4, 0, 1),
    )
    h = {(0, 0, 1): 1}
    for remaining in reversed(range(n - 1)):
        result = defaultdict(int)
        for (a, z, v), value in h.items():
            if not value:
                continue
            for da, dz, coefficient in factors:
                i, j = a + da, z + dz
                # A final term must have a-degree zero and z-degree <= v-degree.
                # Each step can lower (a-degree + z-degree - v-degree) by at most one.
                if i + j > v + 1 + remaining:
                    continue
                weight = value * coefficient
                if i <= remaining:
                    result[i, j, v + 1] += weight
                if 0 < i <= remaining + 1:
                    result[i - 1, j, v] += i * weight
        h = result
    return h


@lru_cache(maxsize=32)
def row(n):
    """Compute the eventual polynomial in O(n^4) arithmetic operations, low power first."""
    if n < 0:
        raise ValueError("n must be nonnegative")
    if n == 0:
        return (1,)

    # Expand f(z)^t in binomial coefficients, t = k + 2 - n.
    scales = [factorial(i) for i in range(n + 1)]
    binomial = [0] * (n + 1)
    for (_, z, m), value in _boundary(n).items():
        degree = m - z
        for i in range((degree + 1) // 2, degree + 1):
            pairs = degree - i
            # 2*pairs <= m, so m! contains the entire power of 2.
            ways = (scales[m] // (2 ** pairs)) * comb(i, pairs)
            binomial[i] += value * ways

    # Each coefficient counts assignments using i specified labels, in free
    # orbits of size i!. Convert from falling factorials to powers of k.
    coefficients = [0] * (n + 1)
    falling = [1]
    for i, value in enumerate(binomial):
        weight, remainder = divmod(value, 4 ** (n - 1) * scales[i])
        if remainder or weight < 0:
            raise ArithmeticError(f"invalid binomial coefficient at n={n}, i={i}")
        for j, c in enumerate(falling):
            coefficients[j] += weight * c
        falling = [a + (2 - n - i) * b for a, b in zip([0] + falling, falling + [0])]
    return tuple(coefficients)


class Transfer:
    """Process one value at a time. Bit 0 is the position leaving the window."""

    def __init__(self, k):
        if k < 0:
            raise ValueError("k must be nonnegative")
        self.k = k
        self.targets = [tuple(self._choices(mask)) for mask in range(1 << k)]
        # M^k e accounts for the k extra values even at length zero.
        vector = [0] * (1 << k)
        vector[-1] = 1
        for _ in range(k):
            vector = self.advance(vector)
        self.initial = vector

    def _choices(self, mask):
        # If bit 0 is clear, one copy of the current value must be used there.
        remaining = 1 + (mask & 1)
        occupied = mask >> 1
        free = [1 << i for i in range(self.k) if not occupied & (1 << i)]
        for size in range(remaining + 1):
            for added in combinations(free, size):
                yield occupied | sum(added)

    def advance(self, vector):
        result = [0] * len(self.targets)
        for weight, choices in zip(vector, self.targets):
            if weight:
                for target in choices:
                    result[target] += weight
        return result

    def terms(self, length):
        """Yield T(n,k) starting at n=0, including the empty array."""
        vector = self.initial
        for i in range(length):
            if i:
                vector = self.advance(vector)
            yield vector[0]


def evaluate(coefficients, k):
    value = 0
    for c in reversed(coefficients):
        value = value * k + c
    return value


def count(n, k):
    """Choose the direction using the length and width of the instance."""
    if n < 0 or k < 0:
        raise ValueError("n and k must be nonnegative")
    if k >= n - 2:
        return evaluate(row(n), k)
    if k == n - 3:
        smaller = row(n - 2)
        excess = evaluate(smaller, k - 1) - evaluate(smaller, k - 2)
        return evaluate(row(n), k) - excess
    transfer = Transfer(k)
    vector = transfer.initial
    for _ in range(n):
        vector = transfer.advance(vector)
    return vector[0]


def row_numerator(n):
    """V_n for the positive-width series, with denominator (1-y)^(n+1)."""
    if n < 0:
        raise ValueError("n must be nonnegative")
    degree = max(n + 1, 2 * n - 2)
    values = [0] + [count(n, k) for k in range(1, degree + 1)]
    denominator = [(-1) ** j * comb(n + 1, j) for j in range(n + 2)]
    numerator = [
        sum(denominator[j] * values[i - j] for j in range(min(i, n + 1) + 1))
        for i in range(degree + 1)
    ]
    while numerator[-1] == 0:
        numerator.pop()
    return tuple(numerator)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="array length")
    parser.add_argument("k", type=int, nargs="?", help="interval width")
    parser.add_argument("--numerator", action="store_true", help="positive-width row numerator")
    args = parser.parse_args()
    if args.n < 0 or (args.k is not None and args.k < 0):
        parser.error("n and k must be nonnegative")
    if args.numerator:
        if args.k is not None:
            parser.error("--numerator takes n only")
        print(*row_numerator(args.n))
    elif args.k is None:
        print(f"Coefficients in ascending order for k >= {max(0, args.n - 2)}")
        print(*row(args.n))
    else:
        print(count(args.n, args.k))

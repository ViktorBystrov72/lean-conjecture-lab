"""Independent tests for the moving-mark difference identities.
Entries of H,C,J are offsets from n, so a tuple need not change with n.
"""

import random
from collections import Counter, defaultdict
from itertools import combinations, product

initial = (), (), (), 0


def cost(X):
    return 2 * X[3] + len(X[1])


def shift(x):
    return tuple(i + 1 for i in x)


def terms(k, X):
    H, C, J, u = X
    w = k + 1
    for ix, x in enumerate(H):
        omitted = H[: ix + 1] + (x + 1,) + shift(H[ix + 1 :])
        truncate = omitted[-1] == 1
        if truncate:
            omitted = omitted[:-1]
        for col, sign in ((x, 1), (x + w, -1)):
            js = tuple(sorted(shift(J) + (col,)))
            yield 1, sign, (omitted, shift(C), js, u + 1)
            if not truncate:
                yield 1, sign, (omitted, tuple(sorted((1,) + shift(C))), js, u + 1)
    yield 2, 1, (H, tuple(sorted((1,) + shift(C))), shift(J), u)
    for ix, x in enumerate(C):
        centers = C[:ix] + shift(C[ix + 1 :])
        for col, sign in ((x, -1), (x + w, 1)):
            yield 3, sign, (H, centers, tuple(sorted(shift(J) + (col,))), u + 1)
    for s, v in Counter(J).items():
        others = tuple(i + (i > s) for i in J if i != s)
        assert s not in others and s + 1 not in others
        affected = []
        for row, col in ((s - k, s), (s + 1, s + 1)):
            if row <= 0 and row not in H:
                affected.append(("A", row, col))
            for i, x in enumerate(C):
                if x == row:
                    affected.append(("Z", i, col))
        for count in range(1, len(affected) + 1):
            for Y in combinations(affected, count):
                newH = tuple(sorted(H + tuple(r for kind, r, _ in Y if kind == "A")))
                removed = {i for kind, i, _ in Y if kind == "Z"}
                newC = tuple(x for i, x in enumerate(C) if i not in removed)
                fixed = others + tuple(col for _, _, col in Y)
                for moved, sign in ((s + 1, 1), (s, -1)):
                    newJ = tuple(sorted(fixed + (moved,) * v))
                    yield 4, sign * (-1) ** (count + 1), (newH, newC, newJ, u + count)


def next_terms(k, X):
    out = Counter()
    for _, coeff, Y in terms(k, X):
        assert cost(Y) > cost(X)
        out[Y] += coeff
    return {key: c for key, c in out.items() if c}


def value(k, n, X, lam):
    """Evaluate by direct assignments, scaled up by lam**(n-|H|+|C|+u)."""
    H, C, J, u = X
    if H and n + H[0] < 1:
        return 0, 0
    start = Counter(n + j for j in J)
    if any(v > 2 for v in start.values()):
        return 0, 0
    rows = sorted(
        [(i, 0) for i in range(1, n + 1) if i - n not in H] + [(n + i, 1) for i in C]
    )
    dp = {(): 1}
    for i, z in rows:
        new = defaultdict(int)
        for old, total in dp.items():
            left = tuple(x for x in old if x >= i)
            if z:
                new[left] -= lam * total
            for x in range(i, i + k + 1):
                if left.count(x) + start[x] < 2:
                    new[tuple(sorted(left + (x,)))] += total
        dp = new
    return sum(dp.values()), len(rows) + u


def residual(k, n, X, lam):
    lhs = [value(k, n + 1, X, lam), value(k, n, X, lam)]
    signed = [(1, *lhs[0]), (-1, *lhs[1])]
    if X[0] and n + X[0][0] == 0:
        signed.append((-1, *value(k, n + 1, X, lam)))
    for Y, c in next_terms(k, X).items():
        signed.append((-c, *value(k, n, Y, lam)))
    m = max(t[2] for t in signed)
    return sum(c * num * lam ** (m - s) for c, num, s in signed)


def check_step():
    rng = random.Random(170125)
    count = 0
    for k in (2, 3, 4, 5, 6):
        for n in (3, 5, 8):
            special = [
                initial,
                ((-1, 0), (1, 1), (0, 1), 2),
                ((-n,), (), (1,), 2),
                ((1 - n,), (), (0, 0), 2),
                ((), (0, 0, 0, 1), (0,), 1),
                ((), (1, 1, 1, k + 2), (k + 1,), 1),
                ((-1,), (-1, -1, -1), (k - 1, k - 1), 2),
                ((-n, -2), (-1, -1), (-1, 0, 1), 3),
            ]
            for _ in range(13):
                H = tuple(sorted(rng.sample(range(-n, 1), rng.randrange(0, 4))))
                C = tuple(sorted(rng.choices(range(-1, k + 3), k=rng.randrange(4))))
                J = tuple(sorted(rng.choices(range(-2, k + 3), k=rng.randrange(1, 5))))
                special.append((H, C, J, len(J)))
            for X in special:
                for lam in (7, 19):
                    actual = residual(k, n, X, lam)
                    assert actual == 0, (k, n, X, lam, actual)
                    count += 1
    print(
        "exact single-step tests (including repeated marks and onsets):",
        count,
        flush=True,
    )


def check_leading(h, k):
    """Enumerate every path that can achieve the minimal cost.
    No pruning based on the predicted sequence of rules.
    In the absence of an omission at a new maximum depth d, at least
    one step per missing level is still needed; use the full alternating
    distance of the leading column or omission as a lower bound.
    """
    assert k > 4 * (4 * h + 1) + 2

    def depth(x):
        return (k // 2 - x) // k

    def reached(Y):
        H, _, J, _ = Y
        return max([0] + [2 * depth(x) for x in H] + [1 + 2 * depth(x) for x in J])

    current = {initial: 1}
    observed = Counter()
    for j in range(1, 4 * h + 1):
        nxt = Counter()
        for X, a in current.items():
            for _, c, Y in terms(k, X):
                _, C, _, u = Y
                if u + max(0, 2 * h - reached(Y)) > 2 * h or cost(Y) > 4 * h:
                    continue
                # At most the first positive advance can consume a Z for free.
                # Allow a second one as a redundant control.
                if len(C) > 2:
                    continue
                if reached(Y) == 2 * h:
                    observed[j, Y] += a * c
                    continue
                nxt[Y] += a * c
        current = {Y: a for Y, a in nxt.items() if a}
        if not current:
            break
    expected = Counter()
    omissions = [1 - h * k]
    pairs = []
    for j in range(1, h + 1):
        if j < h:
            omissions.extend([h - j - j * k, h - j + 1 - j * k])
        pairs.append(1 - (j - 1) * k + 2 * (h - j))
    for bits in product((0, 1), repeat=h):
        cols = []
        for s, bit in zip(pairs, bits):
            cols.extend([s, s + bit])
        Y = (tuple(sorted(omissions)), (), tuple(sorted(cols)), 2 * h)
        expected[2 * h + 1, Y] = -((-1) ** (h - sum(bits)))
    assert {Y: a for Y, a in observed.items() if a} == dict(expected), (
        h,
        observed,
        expected,
    )
    assert min(omissions) == 1 - h * k
    print(
        "depth",
        h,
        "width",
        k,
        "terms",
        len(expected),
        "order",
        2 * h + 1,
        "onset index",
        h * k - 1,
        flush=True,
    )


def check_direct():
    for k, h in [(4, 1), (5, 2), (7, 3)]:
        b = h * k
        H = tuple(
            sorted([1 - b] + [h - j + a - j * k for j in range(1, h) for a in (0, 1)])
        )
        result = 0
        for bits in product((0, 1), repeat=h):
            marks = []
            for j, bit in enumerate(bits, 1):
                s = 1 - (j - 1) * k + 2 * (h - j)
                marks.extend([s, s + bit])
            X = (H, (), tuple(sorted(marks)), 2 * h)
            val, _ = value(k, b, X, 1)
            assert not value(k, b - 1, X, 1)[0]
            result += (-1) ** (h - sum(bits)) * val
        assert result > 0
        print(
            "direct positive count after removing the global minus sign and normalization",
            k,
            h,
            result,
            flush=True,
        )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this check without Python optimization (-O or -OO).")
    check_step()
    for h in range(1, 8):
        check_leading(h, 200)
    check_direct()

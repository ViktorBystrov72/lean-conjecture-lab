"""Exact boundary checks for the two-colour transfer in Second.tex.
Run with the A250351 arrays.py on PYTHONPATH. No use of stored certificates."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import gcd

import numpy as np
from arrays import Transfer


def bits(m):
    while m:
        yield m & -m
        m &= m - 1


@lru_cache(None)
def choices(h, mask):
    return tuple(
        c
        for d in range(3)
        for c in combinations(bits((2 * h - 1) ^ mask), d)
        if (sum(c) | mask) & 1
    )


def pairings(r, b):
    if len(r) + len(b) <= 2:
        yield ()
        yield ()
    elif len(r) + len(b) == 3:
        for p in product(r, b):
            yield (p,)
    else:
        yield tuple(zip(r, b))
        yield tuple(zip(r, reversed(b)))


def endpoint(i, moves, blue_only):
    j = i
    while j in moves:
        j = moves[j]
        assert j != i
    return j if j & blue_only else 0


@lru_cache(None)
def transitions(h, state, skip=False):
    r, b, p, match = state
    if skip:
        r |= h
        b |= h
    answer = Counter()
    for rr, bb in product(choices(h, r), choices(h, b)):
        R = r | sum(rr)
        B = b | sum(bb)
        for links in pairings(rr, bb):
            moves = dict(match + links)

            mark = endpoint(p, moves, B & ~R)
            if not mark:
                continue
            out = tuple(
                (i >> 1, j >> 1)
                for i in bits(R & ~B)
                if (j := endpoint(i, moves, B & ~R))
            )
            assert len(set([mark >> 1] + [j for i, j in out])) == len(out) + 1
            answer[R >> 1, B >> 1, mark >> 1, out] += 1
    return answer


def run(k):
    h = 1 << k
    allbits = h - 1

    def start(A, x):
        return allbits ^ (A | x), allbits ^ A, x, ()

    D = start(0, h // 2)
    C = (h // 4, h // 2, h // 2, ())
    dist = {D: 0}
    reverse = defaultdict(set)
    states = [D]
    period = 0
    tr = []
    nondead = set()
    for s in states:
        a = transitions(h, s)
        if a:
            nondead.add(s)
        for t, v in a.items():
            if t not in dist:
                states.append(t)
                dist[t] = dist[s] + 1
            reverse[t].add(s)
            period = gcd(period, dist[s] + 1 - dist[t])
            tr.append((s, t, v))
    incoming = {C}
    queue = [C]
    for s in queue:
        for t in reverse[s]:
            if t not in incoming:
                incoming.add(t)
                queue.append(t)
    assert nondead == incoming and period == 1 and D in incoming

    def edges():
        for a in range(h):
            for i in bits(allbits ^ a):
                yield a, i

    left = [(a, x) for a, x in edges() if x < h // 2 or not a]
    assert all(start(a, x) in dist for a, x in left)
    index = {s: i for i, s in enumerate(states)}
    e1, e2, wt = map(np.array, zip(*[(index[s], index[t], v) for s, t, v in tr]))
    z = np.ones(len(states))
    for _ in range(1600):
        z2 = np.bincount(e1, weights=z[e2] * wt * 0.5, minlength=len(z))
        mu = z2.max()
        if np.max(abs(z - z2 / mu)) < 1e-14:
            break
        z = z2 / mu
    M = np.zeros((h, h), dtype=object)
    orig = Transfer(k)
    for i, t in enumerate(orig.targets):
        M[list(t), i] = 1
    eig = sorted(np.linalg.eigvals(M.astype(float)), key=abs, reverse=True)
    assert eig[0].real > eig[1].real > abs(eig[2]) and eig[0].imag == eig[1].imag == 0
    assert abs(mu - (eig[0] * eig[1]).real) < 1.0e-10
    print(
        f"k={k} states={len(states)} primitive={len(nondead)} edges={len(tr)} "
        f"period={period} mu={mu:.12f} product={(eig[0] * eig[1]).real:.12f}",
        flush=True,
    )

    # At the right insert a normal common slot for y and require
    # it to be the blue-only marked slot at the end. All skipped
    # slots are filled on insertion. Each step uses twice the weight.
    def check_boundary(B, y):
        @lru_cache(None)
        def complete(s, j):
            if j == h:
                return int(s == start(0, y))
            skip = not (B | y) & j
            return sum(
                v * complete(t, 2 * j) for t, v in transitions(h, s, skip).items()
            )

        values = [complete(s, 1) for s in states]
        complete.cache_clear()
        return values

    right = list(edges()) if k <= 4 else [(0, 1), (allbits - 1, 1), (5, h // 2)]
    checks = 0
    V = np.array([check_boundary(B, y) for B, y in right], dtype=object).T
    N = np.linalg.matrix_power(M, k)
    terms = list(orig.terms(3 * k + 5))
    for n in range(k, 3 * k + 2):
        for a, x in left:
            lhs = V[index[start(a, x)]]
            for j, (b, y) in enumerate(right):
                d = (
                    N[b, allbits ^ a ^ x] * N[b | y, allbits ^ a]
                    - N[b, allbits ^ a] * N[b | y, allbits ^ a ^ x]
                )
                assert lhs[j] == d * (1 << n), (k, n, a, x, b, y, lhs[j], d)
                if a == b == 0 and x == h // 2 and y == 1:
                    m = n - k + 1
                    assert d == terms[m] ** 2 - terms[m - 1] * terms[m + 1]
                checks += 1
        N = M @ N
        W = np.zeros_like(V)
        for s, t, v in tr:
            W[index[s]] += v * V[index[t]]
        V = W
    print(f"k={k} exact boundary minors={checks} PASS", flush=True)
    transitions.cache_clear()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this check without Python optimization (-O or -OO).")
    for k in range(2, 6):
        run(k)

"""Construct late meetings from a finite ternary cover and a repeated difference.

The cover is regenerated from offsets. Every entry is independently checked
in CollatzGapCertificate.lean. The later construction uses exact integers.
"""

from __future__ import annotations

from argparse import ArgumentParser
from functools import cache
from itertools import combinations
from typing import NamedTuple


class Move(NamedTuple):
    k: int
    s: int
    m: int
    n: int
    r: int


@cache
def _offsets(k: int, s: int) -> tuple[list[int], dict[int, int]]:
    """Keep every left offset and the last right offset per ternary class."""
    powers = [3**i for i in reversed(range(k))]
    values = [sum(c << i for i, c in zip(word, powers))
              for word in combinations(range(s), k)]
    return values, {v % (3**k): v for v in values}


def _leaf(k: int, m: int) -> Move | None:
    q = 3**k
    s = q.bit_length() - 1
    if 20 * (1 << s) > 19 * q:
        return None
    left, right = _offsets(k, s)
    candidates = []
    for v in left:
        w = (m << s) + v
        u = right.get(w % q)
        if u is None:
            continue
        n = (w-u) // q
        if 0 < 20*n <= 19*m:
            r = -v * pow(q, -1, 1 << s) % (1 << s)
            candidates.append(Move(k, s, m, n, r))
    return min(candidates, default=None)


@cache
def cover(m: int = 2, k: int = 0):
    """Cover m + 3^k N, first trying a single contraction."""
    node = _leaf(k, m)
    if node:
        return node
    if k == 9:
        raise ArithmeticError(f"uncovered residue {m}")
    return tuple(cover(m + i * 3**k, k+1) for i in range(3))


def certificate(node, indent: int = 2) -> str:
    """Emit the Lean tree consumed by LongGap.check."""
    if isinstance(node, Move):
        return f"(.tip {node.s} {node.n} {node.r})"
    args = [certificate(child, indent+2) for child in node]
    line = "(.fork " + " ".join(args) + ")"
    if len(line) + indent <= 106:
        return line
    return "(.fork\n" + "\n".join(" "*(indent+2) + v for v in args) + ")"


def reduce_gap(m: int) -> tuple[int, int, int]:
    """Return a smaller gap and a length and residue for the forward step."""
    if m < 2:
        raise ValueError("the minimum gap for reduction is two")
    node, j = cover(), m-2
    while not isinstance(node, Move):
        j, digit = divmod(j, 3)
        node = node[digit]
    return node.n + (j << node.s), node.s, node.r


def labels(t: int, v: int) -> tuple[int, int]:
    """Return the state and odd count after exactly t shortcuts."""
    if min(t, v) < 0:
        raise ValueError("expected nonnegative arguments")
    a = 0
    for _ in range(t):
        if v & 1:
            a += 1
            v = 3*v+1
        v //= 2
    return v, a


class Pair(NamedTuple):
    """The dyadic class of x, x+1 after t steps, with labels (z,a), (w,b)."""
    x: int = 0
    t: int = 0
    z: int = 0
    w: int = 1
    a: int = 0
    b: int = 0

    @property
    def gap(self) -> int:
        return 3**(self.a-self.b)*self.w - self.z

    def select(self, s: int, r: int) -> tuple[int, int, int]:
        """Lift x to put the left state in residue r modulo 2^s."""
        mod = 1 << s
        q = (r-self.z)*pow(3**self.a, -1, mod) % mod
        return self.x + (q << self.t), self.z + q*3**self.a, self.w + q*3**self.b

    def extend(self, s: int, r: int) -> Pair:
        x, z, w = self.select(s, r)
        u, i = labels(s, z)
        v, j = labels(s, w)
        return Pair(x, self.t+s, u, v, self.a+i, self.b+j)


def realize(m: int) -> Pair:
    """Start at distance one and finish at m with equal odd counts."""
    if m < 1:
        raise ValueError("a positive gap is required")
    moves = []
    while m > 1:
        m, s, r = reduce_gap(m)
        moves.append((s, r))
    pair = Pair()
    for s, r in reversed(moves):
        pair = pair.extend(s, r)
    return pair


def prepare(h: int, g: int) -> Pair:
    """Prepare an imbalance h and a positive gap g prime to three."""
    if h < 0 or g < 1 or g % 3 == 0:
        raise ValueError("expected h >= 0 and a positive unit gap")
    moves = []
    for _ in range(h):
        s = next(i for i in range(1, 5) if ((g << i)+1) % 9 in (3, 6))
        g = ((g << s)+1)//3
        moves.append(s)
    pair = realize(g)
    for s in reversed(moves):
        pair = pair.extend(s, -pow(3, -1, 1 << s))
    return pair


def repeated(length: int, turns: int, *, short: bool = False) -> Pair:
    """Produce a long separated prefix with one odd step per turn on each side."""
    if length < 2 or turns < 0:
        raise ValueError("expected length >= 2 and turns >= 0")
    q = (1 << length)-3
    h = 1
    residue = 3 % q
    while residue != 1 % q:
        h += 1
        residue = 3*residue % q
    g = (3**h-1)//q
    small = {2: (3, 3), 3: (13, 4327), 4: (11, 1575)}
    pair = Pair().extend(*small[length]) if short and length in small else prepare(h, g)
    if pair.a-pair.b != h or pair.gap != g:
        raise ArithmeticError("the seed does not have the requested difference")
    s = length*turns
    x, z, w = pair.select(s, pow(q, -1, 1 << s))

    def advance(v):
        u, rem = divmod(q*v-1, 1 << s)
        if rem:
            raise ArithmeticError("the prescribed block is not feasible")
        value, rem = divmod(3**turns*u+1, q)
        if rem:
            raise ArithmeticError("inexact endpoint")
        return value

    return Pair(x, pair.t+s, advance(z), advance(w), pair.a+turns, pair.b+turns)


def finish(pair: Pair) -> Pair:
    """Let the trailing count catch up, then shrink the balanced distance."""
    if pair.a < pair.b or pair.gap < 0:
        raise ValueError("expected the left path to lead with nonnegative gap")
    while pair.a > pair.b:
        if pair.gap == 0:
            raise ArithmeticError("a leading state cannot be divisible by three")
        pair = pair.extend(1, 0)
    while pair.gap:
        if pair.gap % 2 == 0:
            pair = pair.extend(1, 0)
        else:
            pair = pair.extend(3, {1: 4, 3: 2, 5: 5, 7: 5}[pair.gap % 8])
    return pair


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    sub.add_parser("certificate")
    sub.add_parser("distance").add_argument("m", type=int)
    path = sub.add_parser("repeat")
    path.add_argument("length", type=int)
    path.add_argument("turns", type=int)
    path.add_argument("--short", action="store_true", help="use shorter seeds for lengths 2 to 4")
    args = parser.parse_args()
    if args.action == "certificate":
        print("def certificate : Cover :=\n  " + certificate(cover()))
    elif args.action == "distance":
        print(realize(args.m))
    else:
        prefix = repeated(args.length, args.turns, short=args.short)
        print(prefix)
        print(finish(prefix))


if __name__ == "__main__":
    main()

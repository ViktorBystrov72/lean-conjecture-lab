"""Finish a synchronized pair at a prescribed odd count and ordinary time.

The left start is represented symbolically if the terminal block is long.
All congruences use integer arithmetic, including the discrete logarithm.
"""

from __future__ import annotations

from argparse import ArgumentParser
from typing import NamedTuple

from verify_gap import Pair, finish, labels, repeated


def phase(value: int, n: int) -> int:
    """Find the unique j in [0, 2*3^(n-1)) with 2^j = value modulo 3^n."""
    if n < 1 or value % 3 == 0:
        raise ValueError("a positive exponent and a ternary unit are required")
    j = value % 3 - 1
    modulus, stride = 3, 2
    for _ in range(1, n):
        modulus *= 3
        j = next(c for c in (j, j+stride, j+2*stride)
                 if pow(2, c, modulus) == value % modulus)
        stride *= 3
    return j


def suffix(m: int) -> int:
    """A unit reaching 4 in 6m shortcuts with m odd inputs."""
    if m < 0:
        raise ValueError("negative suffix weight")
    v, steps = 4, 6*m
    for _ in range(m):
        e = next(i for i in range(1, 5) if ((v << i)-1) % 9 in (3, 6))
        v = ((v << e)-1)//3
        steps -= e
    return v << steps


class Visit(NamedTuple):
    time: int
    odd: int
    prefix: Pair
    k: int
    j: int
    v: int

    def expand(self) -> int:
        """Materialize the start. This takes space proportional to k bits."""
        p = self.prefix
        q, r = divmod((self.v << self.k) - (1 << self.j) - 3*p.z, 3**(p.a+1))
        if r or q < 0:
            raise ArithmeticError("invalid lift")
        return p.x + (q << p.t)


def prescribe(p: Pair, odd: int, time: int | None = None) -> Visit:
    """Place the given meeting prefix in a first-visit layer."""
    if (min(p.x, p.t) < 0 or p.x >= 1 << p.t or p.a != p.b or p.z != p.w
            or labels(p.t, p.x) != (p.z, p.a) or labels(p.t, p.x+1) != (p.w, p.b)):
        raise ValueError("expected a meeting with canonical low bits")
    m = odd - p.a - 1
    v = suffix(m)
    fixed = p.t + 6*m + 2 + odd
    if time is None:
        time = fixed + 2*3**p.a
    k = time-fixed
    if k <= 0:
        raise ValueError("the intermediate block must have positive length")
    modulus = 3**(p.a+1)
    j = phase(pow(2, k, modulus)*v - 3*p.z, p.a+1)
    if j >= k:
        raise ValueError("the selected odd position is outside the block")
    return Visit(time, odd, p, k, j, v)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("length", type=int)
    parser.add_argument("turns", type=int)
    parser.add_argument("--short", action="store_true", help="use shorter seeds for lengths 2 to 4")
    parser.add_argument("--extra", type=int, default=0, help="additional odd inputs")
    parser.add_argument("--time", type=int, help="ordinary time, default uses the uniform bound")
    parser.add_argument("--expand", action="store_true",
                        help="write the left start in hexadecimal, using O(k) bits")
    args = parser.parse_args()
    p = repeated(args.length, args.turns, short=args.short)
    meeting = finish(p)
    result = prescribe(meeting, meeting.a + 1 + args.extra, args.time)
    print("separated through", p.t)
    print(result)
    if args.expand:
        print("x =", hex(result.expand()))


if __name__ == "__main__":
    main()

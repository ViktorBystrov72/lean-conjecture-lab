"""Certify Collatz first times from a finite grid on half the unit circle.

The finite weighted sum of samples is evaluated in the monomial basis.
Every root-of-unity calculation uses enclosures with integer square roots.
The universal polynomial is independent of the query. See arc-samples.md.
"""

from __future__ import annotations

from argparse import ArgumentParser
from fractions import Fraction
from math import isqrt
from typing import Iterable, NamedTuple

from verify_arc_clock import Enclosure, polynomial


class Samples(NamedTuple):
    result: Enclosure
    value: tuple[Fraction, Fraction]
    error: Fraction
    points: int


def cos_interval(r: int, size: int, unit: int) -> tuple[int, int]:
    """Enclose unit*cos(2*pi*r/size), with size a positive power of two."""
    if size < 1 or size & (size-1) or unit < 1:
        raise ValueError("expected positive dyadic size and positive unit")
    r %= size
    r = min(r, size-r)
    signs = []
    while r and 2*r != size and 4*r != size:
        sign = 1 if 4*r < size else -1
        signs.append(sign)
        size //= 2
        r = min(r, size-r)
    lo = hi = unit if r == 0 else (-unit if 2*r == size else 0)
    for sign in reversed(signs):
        a = isqrt(((unit+lo)*unit)//2)
        b = min(unit, isqrt(((unit+hi)*unit)//2)+1)
        lo, hi = (a, b) if sign > 0 else (-b, -a)
    return lo, hi


def kernel(r: int, size: int, bits: int) -> tuple[int, int]:
    """Four box factors. Both output integers use denominator 2**bits."""
    if size < 8 or size & (size-1) or bits < 1:
        raise ValueError("expected dyadic size at least eight and positive precision")
    scale = 1 << bits
    r %= size
    if not r:
        return scale, scale
    if r % 8 == 0:
        return 0, 0
    unit = scale << (2*size.bit_length()+8)
    u, v = cos_interval(r, 8, unit)
    a, b = cos_interval(r, size, unit)
    width = size//8
    lo = scale*(unit-v)**2 // (width**4*(unit-a)**2)
    hi = scale if b == unit else -((-scale*(unit-u)**2) // (width**4*(unit-b)**2))
    return lo, min(scale, hi)


def allowance(x: int, k: int, p: int) -> Fraction:
    """Bound leakage of the full infinite series without an orbit oracle."""
    if x < 1 or k < 0 or p < 2*x or p & (p-1) or (p << k) < 8:
        raise ValueError("expected x > 0, k >= 0, dyadic p >= 2x, p*2**k >= 8")
    # 4**j * 3*x <= 2*p, so (3*x/(2*p))**log_4(6) <= 6**(-j).
    j = ((2*p//(3*x)).bit_length()-1)//2
    near = Fraction(160, 6**(k//2))
    aliases = Fraction(96*x, 5*p*6**j)
    far = Fraction(12*8**4, 5*(x << k)**3)
    return near+aliases+far


def evaluate(terms: Iterable[tuple[int, int]], x: int, k: int, p: int,
             depth: int, bits: int) -> Samples:
    """Apply the exact finite sample functional to the inverse polynomial."""
    if depth < 0 or bits < 1:
        raise ValueError("nonnegative depth and positive precision required")
    err = allowance(x, k, p)
    size = p << k
    target = x << k
    scale = 1 << bits
    lo = hi = count = 0
    for n, cost in terms:
        l, u = kernel(n-target, size, bits)
        lo += target*l >> cost
        hi += (target*u+(1 << cost)-1) >> cost
        count += 1
    a, b = Fraction(lo, scale), Fraction(hi, scale)
    # A missing central term implies b_target <= 2^(-depth-1).
    result = Enclosure(max(0, a-err), min(1, max(b, Fraction(target, 1 << (depth+1)))), count)
    return Samples(result, (a, b), err, 4*(size//8)-3)


def sample(x: int, k: int, p: int, depth: int, *, bits: int = 64) -> Samples:
    return evaluate(polynomial(depth), x, k, p, depth, bits)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("--scale", type=int, default=12)
    parser.add_argument("--period", type=int, default=2048)
    parser.add_argument("--depth", type=int, default=25)
    parser.add_argument("--bits", type=int, default=64)
    args = parser.parse_args()
    try:
        s = sample(args.x, args.scale, args.period, args.depth, bits=args.bits)
    except ValueError as e:
        parser.error(str(e))
    a = s.result
    t = a.time(args.x)
    print(f"terms={a.terms}, grid samples={s.points}")
    print(f"interval=[{a.lower}, {a.upper}]")
    print("inconclusive" if t is None else f"first visit: ordinary={t}")


if __name__ == "__main__":
    main()

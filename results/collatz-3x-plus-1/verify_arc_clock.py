"""Enclose x / 2**D(x) from a localized Fourier integral.

The polynomial depends only on the requested depth. It has exponentially
many possible terms. This is a small, exact demonstration of arc-clock.md,
not a fast substitute for the block algorithms.
"""

from __future__ import annotations

from argparse import ArgumentParser
from collections.abc import Iterable, Iterator
from fractions import Fraction
from typing import NamedTuple


class Enclosure(NamedTuple):
    lower: Fraction
    upper: Fraction
    terms: int

    def time(self, x: int) -> int | None:
        """Read a time only if a single dyadic value x/2**D is possible."""
        if x < 1 or self.lower < 0 or self.upper < self.lower:
            raise ValueError("invalid input or enclosure")
        if not self.lower:
            return None
        maximum = (x // self.lower).bit_length() - 1
        if maximum < 0 or Fraction(x, 1 << maximum) > self.upper:
            raise ArithmeticError("no clock in enclosure")
        if maximum and Fraction(x, 1 << (maximum-1)) <= self.upper:
            return None
        return maximum


def polynomial(depth: int) -> Iterator[tuple[int, int]]:
    """Monomials 2**(-D) z**n of P_depth as pairs (n,D), by inverse layers."""
    if depth < 0:
        raise ValueError("negative polynomial depth")
    # The even preimage is always present. The other is present precisely
    # in class 2 mod 3, except that the edge from 1 to 2 is prohibited.
    stack = [(1, 0, 0)]
    while stack:
        m, cost, level = stack.pop()
        yield m, cost
        if level < depth:
            stack.append((2*m, cost+1, level+1))
            if m != 2 and m % 3 == 2:
                stack.append(((2*m-1)//3, cost+2, level+1))


def _sample(terms: Iterable[tuple[int, int]], x: int, k: int, depth: int,
            bits: int) -> Enclosure:
    # Four equal box factors, support [-1/3, 1/3]. All terms are nonnegative.
    # Off the center the Fourier weight is 81*a**2 / (pi**4 * r**4),
    # with a = 4*sin(pi*r/6)**2. Use 81 < pi**4 < 98.
    a = (0, 1, 3, 4, 3, 1)
    scale = 1 << bits
    center = x << k
    lower = upper = count = 0
    for n, cost in terms:
        count += 1
        r = abs(center-n)
        if r:
            v = a[r % 6]
            if not v:
                continue
            num = (n*v*v) << bits
            den = (r**4) << cost
            lower += (81*num) // (98*den)
        else:
            num = n << bits
            den = 1 << cost
            lower += num // den
        upper += (num + den - 1) // den
    # I >= g(x), and I-g(x) <= 2**(1-k)*B. The truncation omits only
    # b_n <= 2**(-depth-1), whose aggregate uses sum hat(psi) = 4.
    others = Fraction(14 if x == 1 else 7, 1 << k)
    tail = Fraction(4*center+7, 1 << (depth+1))
    return Enclosure(max(Fraction(0), Fraction(lower, scale)-others),
                     min(Fraction(1), Fraction(upper, scale)+tail), count)


def enclose(x: int, k: int, depth: int, *, bits: int | None = None) -> Enclosure:
    """An interval from the universal polynomial, without a path from x."""
    if min(x-1, k, depth) < 0:
        raise ValueError("expected x > 0 and nonnegative k, depth")
    if bits is None:
        bits = depth+k+8
    if bits < 1:
        raise ValueError("expected positive rounding precision")
    return _sample(polynomial(depth), x, k, depth, bits)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("--scale", type=int, default=12, metavar="K",
                        help="frequency is x times 2**K")
    parser.add_argument("--depth", type=int, default=25, metavar="L",
                        help="polynomial depth (cost grows exponentially)")
    args = parser.parse_args()
    if min(args.x-1, args.scale, args.depth) < 0:
        parser.error("expected x > 0 and nonnegative scale, depth")
    result = enclose(args.x, args.scale, args.depth)
    value = result.time(args.x)
    print(f"terms={result.terms}, interval=[{result.lower}, {result.upper}]")
    print("inconclusive" if value is None else f"first visit: ordinary={value}")


if __name__ == "__main__":
    main()

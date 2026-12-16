"""Certify the real sample sum in microscopic-clock.md on an inverse polynomial.

Angles and the unknown common phase may be shifted on the Q-point grid.
This implementation works in the monomial basis. It does not generate a
forward path from the query. Every bound uses integer arithmetic.
"""

from __future__ import annotations

from argparse import ArgumentParser
from collections.abc import Iterator
from math import isqrt
from typing import NamedTuple

from verify_arc_samples import cos_interval


class Grid(NamedTuple):
    limit: int
    budget: int
    k: int
    h: int
    m: int
    repeats: int
    box: int

    @property
    def size(self) -> int:
        return 1 << (self.k+self.h)

    @property
    def count(self) -> int:
        return 2*self.repeats*(self.box-1)+3


class Reading(NamedTuple):
    odd: int | None
    shortcuts: int | None
    lower: int
    upper: int
    bits: int
    terms: int

    @property
    def ordinary(self) -> int | None:
        if self.odd is None or self.shortcuts is None:
            return None
        return self.odd+self.shortcuts


def grid(limit: int, budget: int, k: int) -> Grid:
    if limit < 1 or budget < 0 or k < 3:
        raise ValueError("require limit >= 1, budget >= 0 and scale >= 3")
    h = 2+2*budget+(limit-1).bit_length()
    m = 1 << (4*budget)
    t = max(8, 1+(k-1).bit_length())
    return Grid(limit, budget, k, h, m, m+budget*t+2*h+12, 2 << (h+2*budget))


def polynomial(g: Grid) -> Iterator[tuple[int, int, int]]:
    """Return the indices, shortcut depths and odd counts in P_(k+h,0)."""
    stack = [(1, 0, 0)]
    while stack:
        n, t, d = stack.pop()
        yield n, t, d
        if t < g.k+g.h:
            stack.append((2*n, t+1, d))
            if d < g.budget and n != 2 and n % 3 == 2:
                stack.append(((2*n-1)//3, t+1, d+1))


def _one_minus_cos(r: int, g: Grid, unit: int) -> tuple[int, int]:
    a, b = cos_interval(r, g.size, unit)
    return unit-b, unit-a


def _ratio(a: tuple[int, int], b: tuple[int, int], unit: int) -> tuple[int, int]:
    if b[0] <= 0:
        raise ArithmeticError("insufficient precision in denominator")
    return unit*a[0]//b[1], -((-unit*a[1])//b[0])


def kernel(r: int, g: Grid, unit: int) -> tuple[int, int]:
    """Enclose unit times the 2R-th power of the normalized geometric sum."""
    r %= g.size
    if not r:
        return unit, unit
    if r*g.box % g.size == 0:
        return 0, 0
    a = _one_minus_cos(r*g.box, g, unit)
    u, v = _one_minus_cos(r, g, unit)
    lo, hi = _ratio(a, (g.box**2*u, g.box**2*v), unit)
    hi = min(hi, unit)
    left = right = unit
    exponent = g.repeats
    while exponent:
        if exponent & 1:
            left = left*lo//unit
            right = -((-right*hi)//unit)
        lo = lo*lo//unit
        hi = -((-hi*hi)//unit)
        exponent >>= 1
    return left, right


def _norm_bounds(a: int, b: int) -> tuple[int, int]:
    return max(0, a, -b)**2, max(a*a, b*b)


def _read(x: int, g: Grid, center: int, phase: int, bits: int) -> tuple[int, int, int]:
    """Return bounds on 2**bits * abs(S), and the monomial count."""
    unit = 1 << bits
    target = x << g.k
    denom = _one_minus_cos(target, g, unit)
    re_lo = re_hi = im_lo = im_hi = count = 0
    # Common denominator is unit**3 * 2**shift.
    shift = g.k+g.h+g.m-1
    for n, t, d in polynomial(g):
        count += 1
        dlo, dhi = _ratio(_one_minus_cos(n, g, unit), denom, unit)
        mult = (target*3**d) << (shift+1-(1 << (4*d))-t)
        for a, angle in ((n, center*n+phase), (-n, -center*n-phase)):
            klo, khi = kernel(a-target, g, unit)
            lo, hi = mult*dlo*klo, mult*dhi*khi
            if not hi:
                continue
            c, e = cos_interval(angle, g.size, unit)
            s, f = cos_interval(g.size//4-angle, g.size, unit)
            re_lo += min(lo*c, hi*c)
            re_hi += max(lo*e, hi*e)
            im_lo += min(lo*s, hi*s)
            im_hi += max(lo*f, hi*f)
    a, b = _norm_bounds(re_lo, re_hi)
    c, d = _norm_bounds(im_lo, im_hi)
    # The final strict upper rounding also covers exact square roots.
    return isqrt(a+c) >> (2*bits+shift), (isqrt(b+d) >> (2*bits+shift))+1, count


def read(x: int, g: Grid, *, center: int = 0, phase: int = 0) -> Reading:
    """Use the polynomial readout only. None means the budget is exceeded."""
    if not 1 <= x <= g.limit:
        raise ValueError("query outside the common grid range")
    bits = g.m+3*(g.k+g.h)+32
    while True:
        lo, hi, count = _read(x, g, center, phase, bits)
        if hi-lo <= 1 << (bits-g.m-5):
            break
        bits *= 2
    for d in range(g.budget+1):
        threshold = 1 << (bits-(1 << (4*d))-1)
        if lo > threshold:
            return Reading(d, (x*3**d-1).bit_length(), lo, hi, bits, count)
        if hi >= threshold:
            raise ArithmeticError("a threshold fell within the certified interval")
    return Reading(None, None, lo, hi, bits, count)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("--limit", type=int, help="common maximum start (default x)")
    parser.add_argument("--budget", type=int, default=2, help="small budgets only")
    parser.add_argument("--scale", type=int, default=24)
    parser.add_argument("--center", type=int, default=0, help="center in 1/Q turns")
    parser.add_argument("--phase", type=int, default=0, help="phase in 1/Q turns")
    args = parser.parse_args()
    try:
        g = grid(args.x if args.limit is None else args.limit, args.budget, args.scale)
        result = read(args.x, g, center=args.center, phase=args.phase)
    except ValueError as e:
        parser.error(str(e))
    print(f"terms={result.terms}, grid indices={g.count}, Q={g.size}")
    print(f"abs(S) in [{result.lower}, {result.upper}]/2**{result.bits}")
    if result.odd is None:
        print(f"no first visit with at most {g.budget} odd inputs")
    else:
        print(f"first visit: shortcuts={result.shortcuts}, odd={result.odd}, "
              f"ordinary={result.ordinary}")


if __name__ == "__main__":
    main()

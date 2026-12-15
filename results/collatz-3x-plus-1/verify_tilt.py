"""Exact checks for the common digit law and the synchronization bounds.

The small distribution experiment uses 2**t extensions. The other operations
use integer arithmetic without a search over the free digits.
"""

from __future__ import annotations

from argparse import ArgumentParser
from fractions import Fraction
from typing import NamedTuple

from verify_sync import Label


class Budget(NamedTuple):
    odd: int
    even: int


class Extension(NamedTuple):
    residue: int
    time: int
    label: Label


class Sample(NamedTuple):
    success: Fraction
    misses: Fraction
    distinct: Fraction


def branch(t: int, z: int, row: Label) -> Label:
    """Append t digits to a row. A larger z also includes the unused high part."""
    k, x = row
    if min(t, z, x, k) < 0:
        raise ValueError("negative time, argument or row entry")
    x += 3**k*z
    for _ in range(t):
        if x % 2:
            k += 1
            x = 3*x+1
        x //= 2
    return Label(k, x)


def lower(width: int, start: int | None = None) -> Budget:
    """Necessary counts, optionally using the residue of the actual start."""
    if width < 1 or (start is not None and start < 0):
        raise ValueError("invalid width or start")
    n = width.bit_length()-1
    least = 0
    for s in range(n+1):
        period = 1 << s
        i = period-1 if start is None else (-start-1) % period
        # 2**even >= 1 + ceil(3**s * (width-1-i) / 2**s).
        distance = width-1-i
        cost = (3**s*distance + period-1) // period
        least = max(least, cost.bit_length())
    return Budget(n, least)


def prescribe(start: int, width: int, t: int, odd: int, even: int) -> Extension:
    """Extend a checked t-step block to exactly odd + even shortcuts."""
    if width < 1 or t < 0 or start < 0 or min(odd, even) < t:
        raise ValueError("need a positive width, a nonnegative seed and both budgets >= t")
    common = branch(t, 0, Label(0, start))
    if any(branch(t, 0, Label(0, start+i)) != common for i in range(1, width)):
        raise ValueError("the supplied block has not synchronized by t")
    a, y = common
    size = odd+even-t
    k = odd-a
    modulus = 1 << size
    target = ((1 << k)-1) << (size-k)
    z = (target-y) * pow(3**a, -1, modulus) % modulus
    residue = (start + (z << t)) % (1 << (odd+even))
    return Extension(residue, odd+even, branch(odd+even, 0, Label(0, residue)))


def experiment(start: int, width: int, t: int, ref: Label, bias: Fraction) -> Sample:
    """All rows see the same z. The reference determines its exact weight."""
    if min(start, t, *ref) < 0 or width < 1 or not 0 <= bias < 1:
        raise ValueError("invalid block, reference, time or bias")
    p, q = bias.numerator, bias.denominator
    scale = (2*q)**t
    mass = success = misses = distinct = 0
    for z in range(1 << t):
        pivot = branch(t, z, ref)
        odd = pivot.odd-ref.odd
        weight = (q+p)**(t-odd) * (q-p)**odd
        images = [branch(t, z, Label(0, start+i)) for i in range(width)]
        count = len(set(images))
        mass += weight
        success += weight*(count == 1)
        misses += weight*sum(image != pivot for image in images)
        distinct += weight*count
    if mass != scale:
        raise ArithmeticError("reference weights do not sum to one")
    return Sample(Fraction(success, scale), Fraction(misses, scale), Fraction(distinct, scale))


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--lower", nargs="+", type=int, metavar="WIDTH")
    mode.add_argument("--extend", nargs=5, type=int,
                      metavar=("START", "WIDTH", "TIME", "ODD", "EVEN"))
    mode.add_argument("--law", nargs=5, type=int,
                      metavar=("START", "WIDTH", "TIME", "REF_COUNT", "REF_STATE"))
    parser.add_argument("--bias", type=Fraction, default=Fraction(0))
    args = parser.parse_args()
    try:
        if args.lower:
            for width in args.lower:
                print(width, lower(width))
        elif args.extend:
            print(prescribe(*args.extend))
        else:
            start, width, t, a, y = args.law
            print(experiment(start, width, t, Label(a, y), args.bias))
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()

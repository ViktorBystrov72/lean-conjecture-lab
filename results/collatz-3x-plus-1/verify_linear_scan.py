"""Exact forward tests from linear-scan.md, using only integer comparisons."""

from __future__ import annotations

from argparse import ArgumentParser
from fractions import Fraction


def grow(z: int) -> int:
    return 3 * z + (z & -z)


def scan(d: int, limit: int) -> dict[int, int]:
    """Map each surviving restored image to the least start in its fiber."""
    if d < 0 or limit < 1:
        raise ValueError("need depth >= 0 and a positive cutoff")
    groups = {}
    for x in range(1, limit):
        z, cutoff = x, limit
        for _ in range(d):
            z = grow(z)
            cutoff *= 3
            if z >= cutoff:
                break
        else:
            # A single even start disqualifies the entire fiber, including
            # odd starts encountered before or after it.
            if x % 2 == 0:
                groups[z] = 0
            else:
                groups.setdefault(z, x)
    return {z: x for z, x in groups.items() if x}


def amount(d: int, k: int) -> Fraction:
    """Sum the weights in scan(d, 2**k). Target truncation requires k <= d."""
    if k < 0:
        raise ValueError("negative exponent")
    images = scan(d, 1 << k)
    if not images:
        return Fraction(0)
    three = 3**d
    return sum((Fraction(three, z) for z in images), Fraction(0))


def first_empty(limit: int, max_depth: int) -> int | None:
    """First positive depth with empty scan, or None up to the given bound.

    The smallest restored image comes from an odd start. Equal images
    stay equal. A discarded image can never return below the moving cutoff.
    """
    if limit < 1 or max_depth < 1:
        raise ValueError("need a positive cutoff and depth bound")
    images = range(1, limit, 2)
    cutoff = limit
    for d in range(1, max_depth + 1):
        cutoff *= 3
        images = {z for x in images if (z := grow(x)) < cutoff}
        if not images:
            return d
    return None


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, help="largest cutoff exponent")
    parser.add_argument("depth", type=int, help="positive depth bound")
    args = parser.parse_args()
    if min(args.k, args.depth) < 1:
        parser.error("both arguments must be positive")
    print("k cutoff first_empty")
    for k in range(1, args.k + 1):
        d = first_empty(1 << k, args.depth)
        print(k, 1 << k, d if d is not None else f">{args.depth}")


if __name__ == "__main__":
    main()

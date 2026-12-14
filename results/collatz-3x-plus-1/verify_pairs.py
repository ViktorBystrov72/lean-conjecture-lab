"""Construct disjoint equal-time intervals, including the optimal adjacent pairs."""

from __future__ import annotations

from argparse import ArgumentParser
from typing import NamedTuple

from verify_delay import Clock, check
from verify_linear_scan import grow
from verify_queries import by_time
from verify_residue import prefix


class Copy(NamedTuple):
    start: int
    length: int
    shift: Clock


def _valuation(x: int) -> int:
    return (x & -x).bit_length() - 1


def _phase(value: int, modulus: int) -> int:
    """Index of a unit in the doubling cycle for a power of three."""
    power = 1
    for i in range(2 * (modulus // 3)):
        if power == value % modulus:
            return i
        power = 2 * power % modulus
    raise ValueError("no doubling phase for a multiple of three")


def _two_odd(k: int, y: int, rank: int) -> int:
    """Select the ranked path to y from the class 2 mod 3, ordered by odd positions."""
    top = y << k
    for u in range(k - 1):
        # 9*z + 3*2**u + 2**v = 2**k*y. Force 9*z = 18 mod 27.
        phase = _phase(top - (3 << u) - 18, 27)
        v = u + 1 + (phase - u - 1) % 18
        count = (k + 17 - v) // 18
        if rank < count:
            v += 18 * rank
            return (top - (3 << u) - (1 << v)) // 9
        rank -= count
    raise ArithmeticError("insufficient capacity in the two-odd fibre")


def pair(x: int) -> int:
    """Left endpoint for x. The joint shift is 11 shortcuts and 2 odd inputs.

    Only the first odd step of x is needed, even if x never reaches one.
    """
    check(x, 0)
    j = _valuation(x)
    if x == 1 << j:
        top = 4 << (j + 6)
        u = _phase(top - 6, 9)
        z = (top - (1 << u)) // 3
    else:
        image = grow(x)
        k = _valuation(image)
        y = image >> k
        if y == 1:
            k, y = k - 2, 4
        # Single odd positions have fixed parity, hence j has rank j // 2.
        z = _two_odd(k + 8, y, j // 2)
    return 8 * (z // 3) + 4


def interval(x: int, s: int, a: int, length: int, modulus: int = 1, residue: int = 0) -> Copy:
    """Use a synchronized prefix covering length + modulus - 1 inputs.

    Select a prefix with small odd count. The output has exponentially
    many bits in that count, even though no trajectory to one is evaluated.
    """
    check(x, s)
    width = length + modulus - 1
    if min(length, modulus) < 1 or a < 0 or a + width > 1 << s:
        raise ValueError("the prescribed interval must fit in the binary block")
    endpoint, p = prefix(a, s) if a else (0, 0)
    for i in range(1, width):
        if prefix(a + i, s) != (endpoint, p):
            raise ValueError("the prefix does not synchronize these inputs")

    bit = int(x % 3 == 0)
    target = 4 * x + bit * (x & -x)
    power = 3**p
    k = 6 * power
    # There is one odd position u in this period. The intermediate
    # source (target * 2**k - 2**u) / 3 must equal endpoint + power*bit
    # modulo 3*power. The extra factor 3 clears the denominator.
    top = target << k
    u = _phase(top - 3 * (endpoint + power * bit), 9 * power)
    mid = (top - (1 << u)) // 3
    start = ((mid - endpoint) // power << s) + a
    return Copy(start + (residue - start) % modulus, length, Clock(s + k + 2, p + 1))


def layer(ordinary: int) -> set[int]:
    """Enumerate a small first-visit layer backwards, omitting the cycle edge."""
    check(1, ordinary)
    row = {1}
    for _ in range(ordinary):
        row = {2 * y for y in row} | {y // 3 for y in row if y % 6 == 4 and y > 4}
    return row


def marked_counts(limit: int, budget: int) -> tuple[int, int]:
    """Count pending starts and marked adjacent pairs with both endpoints in range."""
    check(limit + 1, budget)
    total = pairs = 0
    previous = False
    for x in range(1, limit + 1):
        pending = by_time(x, budget) is None
        total += pending
        if previous and pending and x % 8 == 5 and grow(grow(grow(x - 1))) % 2048 == 0:
            pairs += 1
        previous = pending
    return total, pairs


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, nargs="+")
    args = parser.parse_args()
    for x in args.x:
        z = pair(x)
        print(f"{x} -> {z}, {z + 1}   ordinary time shift 13")
    print("layer 12", sorted(layer(12)))


if __name__ == "__main__":
    main()

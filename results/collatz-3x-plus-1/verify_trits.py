"""First arrivals, finite observation words and inverse intervals using integers."""

from __future__ import annotations

from argparse import ArgumentParser
from collections import deque
from typing import Iterator, NamedTuple

from verify_coalescence import Prefix, first_mergers
from verify_delay import Clock, Cycle, check
from verify_joint import ternary
from verify_pairs import _phase
from verify_residue import _cycle


def observations(x: int, budget: int) -> Iterator[int]:
    """The first ternary digit at shortcut times zero through budget."""
    check(x, budget)
    place = 3**ternary(x)
    for _ in range(budget + 1):
        digit = 1 + int(x >= 2*place)
        yield digit
        odd = x % 2
        if digit == 1 and not odd:
            place //= 3
        elif digit == 2 and odd:
            place *= 3
        x = (3*x+1)//2 if odd else x//2


def decode(x: int, budget: int) -> Clock | Cycle | None:
    """Inspect complete five-digit windows. None leaves all outcomes open.

    The three exceptional starts have known clocks without any observations.
    The two powers compare the digit count with the cycle threshold. Only
    a positive cycle certificate triggers a replay to recover the period.
    """
    check(x, budget)
    if x in (1, 2, 4):
        return Clock(x.bit_length() - 1, 0)
    recent = deque(maxlen=5)
    twos, power = 0, 27
    for j, digit in enumerate(observations(x, budget)):
        recent.append(digit)
        if j < 4:
            continue
        s = j - 4
        if recent[0] == digit == 2:
            return Clock(s+3, s+1-twos-ternary(x))
        # The odd power of three exceeds one, so equality is impossible.
        if power.bit_length() <= 2*s:
            return _cycle(x, s)
        if recent[0] == 2:
            twos += 1
        else:
            power *= 9
    return None


def _intervals(word: str, b: int) -> Iterator[tuple[int, int]]:
    if not word or set(word) - {"1", "2"} or b < len(word):
        raise ValueError("require a nonempty word over 1,2 and b >= its length")
    lo = weight = 3**b
    hi = 3*weight
    for digit in word:
        weight *= 2
        if digit == "1":
            weight //= 3
        lo, hi = max(lo, weight), min(hi, 3*weight)
        yield lo, hi


def bounds(word: str, b: int) -> tuple[int, int]:
    """Half-open interval at ternary position b. Empty when lo >= hi."""
    for lo, hi in _intervals(word, b):
        if lo >= hi:
            break
    return lo, hi


def obstruction(word: str) -> int | None:
    """Length of the shortest initial word with no arbitrarily large starts."""
    for i, (lo, hi) in enumerate(_intervals(word, len(word)), start=1):
        if hi <= lo:
            return i
    return None


class Placement(NamedTuple):
    clock: Clock
    cut: int
    branches: int
    starts: tuple[int, ...]


def _tree(y: int, j: int, rank: int) -> int:
    """One of 2**j paths with 6*j shortcuts and j odd inputs."""
    for _ in range(j):
        # Require (64*y - 2**u)/3 to be 1 or 2 modulo three.
        top = y << 6
        u = _phase(top - 3*(1 + rank % 2), 9)
        y = (top - (1 << u)) // 3
        rank //= 2
    return y


def _route(leaf: Prefix, z: int, time: int, number: int,
           modulus: int, residue: int) -> Placement | None:
    s, a, p, endpoint = leaf
    power = 3**p
    k = 2*power
    j = (number - 1).bit_length()
    while True:
        d = p + 1 + j
        t = time - 2 - d
        u = s + k + 6*j
        if t < u + 2*d + 3*z + 2:
            return None
        top = 4 << t
        b = ternary(top // (3*z+1))
        if top // 3**b == 3*z+1:
            break
        j += 1
    y = 4 << (t-u)
    starts = []
    for rank in range(number):
        target = _tree(y, j, rank) << k
        v = _phase(target - 3*endpoint, 3*power)
        mid = (target - (1 << v)) // 3
        x = ((mid - endpoint) // power << s) + a
        starts.append(x + (residue - x) % modulus)
    return Placement(Clock(t+2, d), b-d+1, j, tuple(starts))


def arrange(z: int, time: int, width: int = 1, number: int = 1, modulus: int = 1,
            residue: int = 0, max_odd: int = 4) -> Placement | None:
    """Build intervals with ternary head z and prescribed first ordinary time.

    Only synchronized leaves with at most max_odd initial odd steps are tried.
    A failed construction does not rule out other starts at that time.
    """
    if min(z, width, number, modulus) <= 0 or min(time, max_odd) < 0:
        raise ValueError("invalid head, dimensions, time or odd budget")
    for leaf in first_mergers(width + modulus - 1, max_odd):
        placement = _route(leaf, z, time, number, modulus, residue)
        if placement:
            return placement
    return None


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", nargs="*", type=int)
    parser.add_argument("--budget", type=int, default=1000)
    parser.add_argument("--word")
    parser.add_argument("--arrange", nargs=6, type=int,
                        metavar=("HEAD", "TIME", "WIDTH", "NUMBER", "MOD", "RES"))
    args = parser.parse_args()
    if args.word is not None:
        lo, hi = bounds(args.word, len(args.word))
        print("interval", (lo, hi) if lo < hi else "empty",
              "first obstruction", obstruction(args.word))
    if args.arrange:
        print(arrange(*args.arrange))
    for x in args.x:
        answer = decode(x, args.budget)
        if isinstance(answer, Clock):
            word = "".join(map(str, observations(x, min(args.budget, answer.t+1))))
            print(x, answer, "ordinary", answer.time, "first obstruction", obstruction(word))
        else:
            print(x, answer if answer else "pending")


if __name__ == "__main__":
    main()

"""Integer clock predictions and certificates built from independent pieces.

No test below infers nontermination from a failed certificate. The Python
loops evaluate the independent jobs serially. See balanced-clock.md for
the parallel depth bound, which concerns circuits, not this interpreter.
"""

from __future__ import annotations

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple, Sequence

from verify_delay import Clock, check


def level(x: int, a: int, b: int, target: int) -> int:
    """Least n with x * (3**a)**n <= target * (2**b)**n."""
    check(x, 0)
    if a < 0 or b <= 0 or target <= 0 or 3**a >= 1 << b:
        raise ValueError("positive target and a contracting block required")
    if x <= target:
        return 0
    lo, hi = 0, 1
    while x * 3**(a * hi) > target << (b * hi):
        hi *= 2
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if x * 3**(a * mid) <= target << (b * mid):
            hi = mid
        else:
            lo = mid
    return hi


def forecast(x: int) -> int:
    """Candidate odd count. The candidate ordinary time is three times this."""
    return level(x, 1, 2, 1)


def six(x: int) -> Clock | None:
    """Six-bit windows. The endpoint before the final two divisions is 4."""
    n = level(x, 1, 6, 4)
    if 3 << (6 * n) >= 3**n * x:
        return None
    mask = {15, 19, 20, 31, 39, 41}
    if all(((3**j * x - 1) >> (6 * j)) & 63 in mask for j in range(n)):
        return Clock(6 * n + 2, n)
    return None


@lru_cache(maxsize=32768)
def _label(bits: int, residue: int) -> tuple[int, int]:
    """Endpoint and odd count from a low word, by balanced composition."""
    if bits == 0:
        return 0, 0
    if bits == 1:
        return (2, 1) if residue else (0, 0)
    left = bits // 2
    y, u = lift(residue, left)
    z, v = lift(y, bits - left)
    return z, u + v


def lift(y: int, bits: int) -> tuple[int, int]:
    """Read a precomputed affine branch for any nonnegative integer y."""
    if y < 0 or bits < 0:
        raise ValueError("negative input or block length")
    high, low = divmod(y, 1 << bits)
    v, a = _label(bits, low)
    return 3**a * high + v, a


def fixed(x: int, a: int, b: int) -> Clock | None:
    """Diagonal windows with a odd inputs per b shortcuts and target 4."""
    n = level(x, a, b, 4)
    p, s = 3**a, 1 << b
    if 4 * p > 3 * s:
        raise ValueError("the level test requires 2**b / 3**a >= 4/3")
    if 3 << (b * n) >= p**n * x:
        return None
    for j in range(n):
        y = ((p**j * x - 1) >> (b * j)) % s + 1
        z, count = lift(y, b)
        if count != a or s * z - p * y > s - p:
            return None
    return Clock(b * n + 2, a * n)


def read(x: int, i: int) -> int:
    """The predicted endpoint at the cut after i odd inputs."""
    return ((3**i * x - 1) >> (2 * i)) + 1


def certificate(x: int, cuts: Sequence[int]) -> Clock | None:
    """Verify supplied cut positions without accepting any supplied states."""
    d = forecast(x)
    if not cuts or cuts[0] != 0 or cuts[-1] != d:
        return None
    if any(j <= i for i, j in zip(cuts, cuts[1:])):
        return None
    if all(lift(read(x, i), 2 * (j - i)) == (read(x, j), j - i)
           for i, j in zip(cuts, cuts[1:])):
        return Clock(2 * d, d)
    return None


def short_cuts(x: int, limit: int) -> list[int] | None:
    """Return the finest partition if all its gaps fit within limit.

    Every two valid prefix cuts determine a valid piece between them.
    Testing from the most recent cut therefore finds every cut with
    one lift per index. No other partition can reduce the largest gap.
    """
    d = forecast(x)
    if limit < 1:
        raise ValueError("positive piece limit required")
    cuts = [0]
    start = x
    for j in range(1, d + 1):
        gap = j - cuts[-1]
        end = read(x, j)
        if lift(start, 2 * gap) == (end, gap):
            cuts.append(j)
            start = end
        elif gap == limit:
            return None
    return cuts if cuts[-1] == d else None


class State(NamedTuple):
    layer: int
    odd: int
    carry: int


def graph(x: int, horizon: int, jump: int, radius: int | None = None) -> Clock | None:
    """Build simultaneous short links and compose by pointer doubling.

    A radius, if supplied, retains only states with |2*odd-layer| <= radius.
    The horizon counts shortcuts. A hit at the horizon is included.
    """
    check(x, horizon)
    if jump < 1 or (radius is not None and radius < 0):
        raise ValueError("positive jump and nonnegative radius required")
    if x == 1:
        return Clock(0, 0)
    jump = min(jump, horizon)
    band = horizon if radius is None else min(radius, horizon)
    powers = [x * 3**a for a in range(horizon + 1)]

    def edge(i: int, a: int, y: int) -> State | Clock | None:
        if y == 1:
            return Clock(i, a)
        for length in range(1, min(jump, horizon - i) + 1):
            z, count = lift(y, length)
            j, b = i + length, a + count
            if z == 1:
                return Clock(j, b)
            if j == horizon:
                return None
            c = z - (powers[b] >> j)
            if 0 <= c <= jump + 1 and abs(2 * b - j) <= band:
                return State(j, b, c)
        return None

    links: dict[State, State | Clock | None] = {}
    for i in range(horizon):
        lo, hi = max(0, (i - band + 1) // 2), min(i, (i + band) // 2)
        for a in range(lo, hi + 1):
            base = powers[a] >> i
            for c in range(0 if base else 1, jump + 2):
                links[State(i, a, c)] = edge(i, a, base + c)

    origin = State(0, 0, 0)
    for _ in range(horizon.bit_length()):
        result = links[origin]
        if not isinstance(result, State):
            return result
        links = {node: links[dest] if isinstance(dest, State) else dest
                 for node, dest in links.items()}
    result = links.get(origin)
    return result if isinstance(result, Clock) else None


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("--limit", type=int, default=32, help="maximum odd count per cut")
    parser.add_argument("--graph", type=int, metavar="B", help="also test B shortcut layers")
    parser.add_argument("--jump", type=int, default=8, help="maximum local link in the graph")
    parser.add_argument("--radius", type=int, help="optional bound on the counter imbalance")
    args = parser.parse_args()
    x = args.x
    d = forecast(x)
    print(f"base 4/3 prediction (unverified): d={d}, ordinary time={3*d}")
    cuts = short_cuts(x, args.limit)
    result = None if cuts is None else certificate(x, cuts)
    if result is not None:
        print(f"certified at cuts {cuts}")
    if result is None:
        result = six(x)
        if result is not None:
            print("certified by the six-bit test")
    if args.graph is not None:
        other = graph(x, args.graph, args.jump, args.radius)
        if other is not None:
            if result is not None and result != other:
                raise ArithmeticError("the certificates disagree")
            result = other
            print("certified by the graph")
    if result is None:
        print("no certificate within these limits")
    else:
        print(f"first visit: shortcuts={result.t}, odd={result.d}, ordinary={result.time}")


if __name__ == "__main__":
    main()

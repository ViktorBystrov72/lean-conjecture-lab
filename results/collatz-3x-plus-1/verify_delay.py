"""Exact first visits, an integer crossing test, and parity-based forecasts."""

from __future__ import annotations

from argparse import ArgumentParser
from fractions import Fraction
from math import log, sqrt
from typing import Iterator, NamedTuple, Sequence

from verify_linear_scan import grow


class Clock(NamedTuple):
    t: int
    d: int

    @property
    def time(self) -> int:
        return self.t + self.d

    @property
    def skew(self) -> int:
        return 2 * self.d - self.t

    def residue(self, x: int) -> Fraction:
        return Fraction(1 << self.t, x * 3**self.d)


class Cycle(NamedTuple):
    vertex: int
    entry: int
    period: int


class Unresolved(NamedTuple):
    vertex: int
    elapsed: int


class Alarm(NamedTuple):
    s: int
    odd: int

    @property
    def interval(self) -> tuple[int, int]:
        elapsed = self.s + self.odd
        return (8357 * elapsed + 8359) // 8360, elapsed + 261


def check(x: int, budget: int) -> None:
    if x < 1 or budget < 0:
        raise ValueError("require a positive start and a nonnegative budget")


def clock(x: int, depth: int) -> Clock | Cycle | Unresolved:
    """Inspect the first depth + 1 restored images, starting at depth zero.

    The odd part is the ordinary state at time t + d, where t is the
    exponent of two in the image. A repeated odd part proves a cycle.
    """
    check(x, depth)
    z = x
    seen = {}
    for d in range(depth + 1):
        t = (z & -z).bit_length() - 1
        y = z >> t
        if y == 1:
            return Clock(t, d)
        if y in seen:
            return Cycle(y, seen[y], t + d - seen[y])
        if d == depth:
            return Unresolved(y, t + d)
        seen[y] = t + d
        z = grow(z)
    raise AssertionError("unreachable")


def from_positions(t: int, positions: Sequence[int], *, cycle: bool = False) -> int | None:
    """Recover a positive first-visit start or a nontrivial cycle from an offset.

    No trajectory is evaluated. Positions are zero-based and strictly increasing.
    For a first visit the last two shortcuts, when present, must be even.
    """
    if t < 0:
        raise ValueError("require nonnegative shortcut time")
    boundary = t if cycle else max(0, t - 2)
    w, prev = 0, -1
    for i in positions:
        if not prev < i < boundary:
            return None
        w = 3 * w + (1 << i)
        prev = i
    power = 3 ** len(positions)
    if cycle:
        den = (1 << t) - power
        if den <= 0:
            return None
        x, rem = divmod(w, den)
        return x if not rem and x > 2 else None
    x, rem = divmod((1 << t) - w, power)
    return x if not rem and x > 0 else None


def alarm(x: int, limit: int) -> Alarm | None:
    """First crossing through shortcut time limit, continuing past 1 if needed."""
    check(x, limit)
    threshold = (x**147).bit_length() - 147 * 13
    odd = 0
    for s in range(limit + 1):
        if 147 * s - 233 * odd >= threshold:
            return Alarm(s, odd)
        if s < limit:
            if x & 1:
                odd += 1
                x = 3 * x + 1
            x >>= 1
    return None


def forecast(x: int, steps: int) -> float:
    """Read at most steps shortcut parities. Return an earlier exact hit if seen."""
    check(x, steps)
    y = x
    odd = 0
    for s in range(steps):
        if y == 1:
            return float(s + odd)
        if y & 1:
            odd += 1
            y = 3 * y + 1
        y >>= 1
    if y == 1:
        return float(steps + odd)
    return (3 * log(x) + (2 * odd - steps) * log(6)) / log(4 / 3)


def chain(k: int, s: int, m: int) -> Iterator[tuple[int, Clock]]:
    """Use the elementary 3m + 4 overhead and deterministic small predecessors."""
    if s < 1 or m < 0 or k < s + 3 * m + 4:
        raise ValueError("require s >= 1, m >= 0, k >= s + 3m + 4")
    y, t = 5, 4
    for i in range(m + 1):
        b = (y // 3).bit_length() - 1
        z = y
        for r in (0, 2, 4):
            x, rem = divmod(z << (k - b - r), 3)
            if rem == 1:
                yield x, Clock(k + t - b, i + 2)
                break
            z = 4 * z + 1
        else:
            raise AssertionError("missing width adjustment")
        if i == m:
            break
        for g in range(1, 5):
            z, rem = divmod(y << g, 3)
            if rem == 1 and z >= 5 and z % 3:
                y, t = z, t + g
                break
        else:
            raise AssertionError("missing odd unit predecessor")


def profile(k: int, depth: int) -> None:
    """An optional finite experiment. Use all starts, including even ones."""
    check(1, k)
    check(1, depth)
    n = 1 << k
    horizons = sorted({0, k // 2, k, 2 * k})
    sums = {s: [0.0, 0.0, 0.0, float("-inf"), 0, 0] for s in horizons}
    longest, largest = (-1, 0), (Fraction(0), 0)
    for x in range(n, 2 * n):
        c = clock(x, depth)
        if not isinstance(c, Clock):
            raise RuntimeError(f"incomplete block at {x}: {c}")
        longest = max(longest, (c.time, -x))
        largest = max(largest, (c.residue(x), -x))
        for s, row in sums.items():
            err = forecast(x, s) - c.time
            row[0] += abs(err)
            row[1] += err * err
            row[2] += err
            if -err > row[3]:
                row[3:5] = [-err, x]
            row[5] += c.t <= s
    print(f"k={k} n={n} max_time={longest[0]} at {-longest[1]} "
          f"max_R={largest[0]} at {-largest[1]}")
    print("s MAE RMSE bias max_underestimate at already_hit")
    for s, (a, b, c, u, x, h) in sums.items():
        print(s, f"{a/n:.9f} {sqrt(b/n):.9f} {c/n:.9f} {u:.9f}", x, h)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--start", type=int)
    mode.add_argument("--chain", nargs=3, type=int, metavar=("K", "S", "M"))
    mode.add_argument("--profile", type=int, metavar="K")
    parser.add_argument("--prefix", type=int, default=0, help="forecast in shortcut steps")
    parser.add_argument("--depth", type=int, default=10000, help="odd step budget")
    parser.add_argument("--limit", type=int, default=10000, help="shortcut budget for the alarm")
    args = parser.parse_args()
    if args.chain:
        print("start shortcuts odd ordinary")
        for x, c in chain(*args.chain):
            print(x, c.t, c.d, c.time)
    elif args.profile is not None:
        profile(args.profile, args.depth)
    else:
        x = args.start
        print("forecast", forecast(x, args.prefix))
        a = alarm(x, args.limit)
        print("alarm", (a, a.interval) if a else "unresolved within budget")
        c = clock(x, args.depth)
        if isinstance(c, Clock):
            print("first visit", c.time, c, "skew", c.skew, "residue", c.residue(x))
        else:
            print(c)


if __name__ == "__main__":
    main()

"""Recover exact clocks *under a run bound* from a binary prefix.

The caller supplies the total bit length, not the missing low bits.
Outside the promise a prediction need not be correct. A separate test
on the complete start checks the promise and clocks by run identities.
See prefix-clocks.md for the proof and the asymptotic bit cost.
"""

from __future__ import annotations

from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from typing import Iterator, NamedTuple

from verify_delay import Clock, check


class Prediction(NamedTuple):
    clock: Clock
    bits: int
    bands: int


def _twos(z: int) -> int:
    return (z & -z).bit_length() - 1


def by_runs(x: int, runs: int) -> Clock | None:
    """Check the promise on a full input using at most runs block identities."""
    check(x, runs)
    t = _twos(x)
    y = x >> t
    d = 0
    for _ in range(runs):
        if y == 1:
            break
        a = _twos(y + 1)
        bottom = 3**a * ((y + 1) >> a) - 1
        b = _twos(bottom)
        y = bottom >> b
        d += a
        t += a + b
    return Clock(t, d) if y == 1 else None


def tails(bits: int, runs: int) -> Iterator[tuple[int, Clock]]:
    """Every odd start of at most bits bits with at most runs odd runs."""
    if bits < 1 or runs < 0:
        raise ValueError("positive bit length and nonnegative run count required")
    yield 1, Clock(0, 0)
    if not runs:
        return
    # If z has at most bits bits then 3**a * (z+1)/2**a < 2**(2*bits).
    for y, suffix in tails(2*bits, runs-1):
        if y % 3 == 0:
            continue
        for b in range(3 if y == 1 else 1, 2*bits - y.bit_length() + 1):
            q = (y << b) + 1
            a = 0
            while q % 3 == 0:
                a += 1
                q //= 3
                z = (q << a) - 1
                if z > 1 and z.bit_length() <= bits:
                    yield z, Clock(suffix.t+a+b, suffix.d+a)


def floor_sum(n: int, m: int, a: int, b: int) -> int:
    """Sum floor((a*i+b)/m) for 0 <= i < n by Euclidean division."""
    if n < 0 or m < 1:
        raise ValueError("invalid floor sum")
    result = 0
    while True:
        qa, a = divmod(a, m)
        qb, b = divmod(b, m)
        result += qa*(n*(n-1)//2) + qb*n
        if a*n+b < m:
            return result
        n, b = divmod(a*n+b, m)
        m, a = a, m


def rotation(n: int, m: int, a: int, b: int, width: int) -> int | None:
    """Unique 1 <= i <= n with (a*i+b) % m < width, 0 if multiple."""
    if n < 1 or m < 1 or not 0 < width <= m:
        raise ValueError("invalid modular interval")

    def count(k: int) -> int:
        return floor_sum(k, m, a, b+a) - floor_sum(k, m, a, b+a-width)

    hits = count(n)
    if hits != 1:
        return 0 if hits else None
    lo, hi = 0, n
    while hi-lo > 1:
        mid = (lo+hi)//2
        if count(mid):
            hi = mid
        else:
            lo = mid
    return hi


def _ln_ratio(x: int, y: int, bits: int) -> int:
    """Lower sum for 2**bits * ln(x/y), for y <= x <= 2*y."""
    top, bottom = x-y, x+y
    value = (top << bits) // bottom
    top *= top
    bottom *= bottom
    total = 0
    for j in range(bits):
        if not value:
            break
        total += (2*value) // (2*j+1)
        value = (value*top) // bottom
    return total


@lru_cache(maxsize=64)
def _ln2(bits: int) -> int:
    return _ln_ratio(2, 1, bits)


def log_index(x: int, bits: int) -> int:
    """Within two units of 2**bits * log2(x). No floating point."""
    if x < 1 or bits < 1:
        raise ValueError("positive integer and precision required")
    shift = x.bit_length()-1
    work = bits + bits.bit_length() + 12
    numerator = _ln_ratio(x, 1 << shift, work)
    return (shift << bits) + (numerator << bits) // _ln2(work)


def _extend(clock: Clock, t: int, d: int) -> Clock:
    return Clock(t+clock.t, d+clock.d)


def _band(n: int, prefix: int, runs: int, odd: bool, r: int,
          bound: int, *, max_time: int | None = None) -> tuple[bool, Clock | None]:
    """A resolved band is empty or votes for one pair. False asks for more bits."""
    p = prefix.bit_length()
    bits = p + bound.bit_length() + 4
    unit, scale = 1 << (bits-p), 1 << bits
    high = (2*runs+4)*unit
    width = high + unit + 1
    if width > scale:
        return False, None
    gamma = log_index(3, bits)
    lead = log_index(prefix, bits)
    vote = None
    if not odd:
        y = prefix >> _twos(prefix)
        if y.bit_length() <= r:
            suffix = by_runs(y, runs)
            if suffix is not None:
                vote = _extend(suffix, n-y.bit_length(), 0)
    for y, suffix in tails(r, runs-1):
        if y % 3 == 0:
            continue
        offset = lead - log_index(y, bits) + high
        a = rotation(bound, scale, gamma, offset, width)
        if a is None:
            continue
        if not a or vote is not None:
            return False, None
        s = n-p + (offset + a*gamma) // scale
        if a <= s <= (2*bound if max_time is None else max_time):
            vote = _extend(suffix, s, a)
    return True, vote


def predict(n: int, prefix: int, runs: int, *, odd: bool = False) -> Prediction | None:
    """Read a prefix of an n-bit start. Return None if there is no decision.

    The prediction is guaranteed if the first visit uses <= runs odd runs
    and, when odd=True, the start is odd. The prefix includes the leading 1.
    """
    if n < 1 or prefix < 1 or prefix.bit_length() > n or runs < 0:
        raise ValueError("invalid bit length, prefix or run bound")
    available = prefix.bit_length()
    if n == 1:
        return Prediction(Clock(0, 0), 1, 0)
    if not runs:
        if odd:
            return None
        # The promise alone says x is the only n-bit power of two.
        # Use by_runs (or --check) to validate it on a full start.
        return Prediction(Clock(n-1, 0), 1, 0)
    bound = n << runs
    needed = runs if odd else runs+1
    bands = 2*runs - int(odd)
    counts: Counter[Clock] = Counter()
    r = 1
    for j in range(bands):
        p = max(r+1, (2*runs+6).bit_length())
        while True:
            p = min(p, available)
            if p == n:
                answer = by_runs(prefix, runs)
                return None if answer is None else Prediction(answer, n, j)
            if p <= r:
                return None
            top = prefix >> (available-p)
            resolved, vote = _band(n, top, runs, odd, r, bound)
            if resolved:
                break
            if p == available:
                return None
            p *= 2
        if vote is not None:
            counts[vote] += 1
            if counts[vote] >= needed:
                return Prediction(vote, p, j+1)
        r = p
    # For a promised even or unrestricted start the only tie requires
    # that its very first odd input has at most r bits.
    if not odd:
        y = top >> _twos(top)
        suffix = by_runs(y, runs)
        if suffix is not None:
            return Prediction(_extend(suffix, n-y.bit_length(), 0), r, bands)
    return None


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("length", type=int, help="bit length n of the start")
    parser.add_argument("prefix", type=lambda v: int(v, 0),
                        help="available leading bits, e.g. 0b10101 or 0x9a")
    parser.add_argument("--runs", type=int, required=True, help="upper bound k")
    parser.add_argument("--odd", action="store_true", help="promise an odd start")
    parser.add_argument("--check", type=int, metavar="X",
                        help="also check the promise and result on the full start")
    args = parser.parse_args()
    n, w, k = args.length, args.prefix, args.runs
    if n < 1 or w < 1 or w.bit_length() > n or k < 0:
        parser.error("require 1 <= prefix length <= n and k >= 0")
    if args.check is not None:
        x = args.check
        if x <= 0 or x.bit_length() != n or x >> (n-w.bit_length()) != w:
            parser.error("the full start disagrees with the supplied prefix")
        if args.odd and not x % 2:
            parser.error("the full start is even")
        verified = by_runs(x, k)
        if verified is None:
            print("the full input has no first visit with this run bound")
            return
    result = predict(n, w, k, odd=args.odd)
    if result is None:
        print("no prediction from this prefix and promise")
        return
    c = result.clock
    if args.check is not None and verified != c:
        raise ArithmeticError("the verified clock contradicts the prediction")
    status = "verified" if args.check is not None else "under the run promise"
    print(f"{status}: shortcuts={c.t}, odd={c.d}, ordinary={c.time}, "
          f"prefix bits={result.bits}, bands={result.bands}")


if __name__ == "__main__":
    main()

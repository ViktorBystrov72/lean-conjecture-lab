"""Query a few bits of a start promised to reach 1 in at most one or two odd runs.

The input length is given separately. Positions are numbered from 1 at
the most significant end. Only --check needs access to a complete start.
Nothing here verifies a run promise from a partial observation.
"""

from __future__ import annotations

from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from typing import Callable, NamedTuple

from verify_delay import Clock
from verify_prefix_clocks import _band, by_runs, log_index, tails


class Result(NamedTuple):
    clock: Clock | None
    positions: tuple[int, ...]


class _Bits:
    def __init__(self, n: int, bit: Callable[[int], int]):
        if n < 1:
            raise ValueError("the bit length must be positive")
        self.n, self.bit = n, bit
        self.read: dict[int, int] = {}

    def __call__(self, i: int) -> int:
        if not 1 <= i <= self.n:
            raise IndexError(i)
        if i not in self.read:
            b = self.bit(i)
            if b not in (0, 1) or (i == 1 and b != 1):
                raise ValueError(f"invalid bit {b} at position {i}")
            self.read[i] = b
        return self.read[i]

    def window(self, skip: int, length: int) -> int:
        w = 0
        for i in range(skip+1, skip+length+1):
            w = 2*w + self(i)
        return w


def _ternary_length(n: int) -> int:
    g = 0
    while n:
        g += 1
        n //= 3
    return g


@lru_cache(maxsize=64)
def _approximation(g: int) -> tuple[int, int, int]:
    """Return q and numerator and denominator of 1 - 2**(-|q log2(3)-l|)."""
    limit = 512*g
    bits = 2*limit.bit_length()+4
    scale = 1 << bits
    gamma = log_index(3, bits)
    # Convergents of the rational approximation, stopping before
    # the next denominator would exceed limit.
    x, y = gamma, scale
    l0, l, q0, q = 0, 1, 1, 0
    while y:
        a, r = divmod(x, y)
        if q0+a*q > limit:
            break
        x, y = y, r
        l0, l, q0, q = l, l0+a*l, q, q0+a*q
    z, w = 3**q, 1 << l
    return q, abs(z-w), max(z, w)


def _theta(a: int, p: int) -> int:
    z = 3**a
    return (1 << (z.bit_length()-1+p)) // z


def _next_one(a: int, p: int) -> int:
    z = 3**a
    r = (1 << (z.bit_length()-1+p)) % z
    return p + (z//r).bit_length()  # z is odd and 0 < r < z


def _one_run(bits: _Bits) -> Clock | None:
    n = bits.n
    g = _ternary_length(2*n)
    q, num, den = _approximation(g)
    w = 0
    labels = list(range(1, g+1))
    for p in range(1, min(n, q.bit_length()+4)+1):
        w = 2*w + bits(p)
        labels = [a for a in labels if _theta(a, p) == w]
        if len(labels) <= 1:
            break
    short = by_runs(w, 1)
    if p == n:
        return short
    if short is not None:
        short = Clock(short.t+n-p, short.d)

    def retained(a: int, cutoff: int) -> bool:
        j = _next_one(a, cutoff)
        return j <= n and bool(bits(j))

    if len(labels) <= 1:
        if not labels:
            return short
        a = labels[0]
        long = Clock(n+(3**a).bit_length()-1, a)
        if short == long or short is None:
            return long
        return long if retained(a, p) else short
    if q <= g:
        size = (g+q-1)//q
        s = (den // (4*size*num)).bit_length()-1
        h = (size-1).bit_length()+6
        f = s+h
        if f < n:
            w2 = bits.window(s, h)
            for a in labels:
                if a > q and _theta(a, f) % (1 << h) == w2 and retained(a, f):
                    return Clock(n+(3**a).bit_length()-1, a)
    for a in labels:
        if a <= q and retained(a, p):
            return Clock(n+(3**a).bit_length()-1, a)
    return short


def one_run(n: int, bit: Callable[[int], int]) -> Result:
    """Optimal up to an additive constant, even for arbitrary starting parity."""
    bits = _Bits(n, bit)
    return Result(_one_run(bits), tuple(bits.read))


def _max_lift(y: int, bound: int) -> int:
    """Largest v_3(2**b*y+1) over 1 <= b <= bound, by lifting the residue of b."""
    if y < 1 or bound < 1:
        raise ValueError("require y and bound positive")
    if y % 3 == 0:
        return 0
    b = 1 if y % 3 == 1 else 2
    if b > bound:
        return 0
    # At level j we know the least positive solution modulo step = 2*3**(j-1).
    # The first precision suffices to isolate at most one candidate exponent.
    mod = 3 ** (bound.bit_length()+1)
    step, jump, level, power = 2, 4, 1, 3
    value = (y << b) % mod
    while step < bound:
        power *= 3
        while (value+1) % power:
            b += step
            if b > bound:
                return level
            value = (value*jump) % mod
        step *= 3
        jump = pow(jump, 3, mod)
        level += 1
    while value == mod-1:
        mod *= mod
        value = (y * pow(2, b, mod)) % mod
    while (value+1) % (power*3) == 0:
        level += 1
        power *= 3
    return level


@lru_cache(maxsize=128)
def _low_bound(n: int, r: int) -> int:
    """At most one run starts above the threshold. Bound d without Yu's constant."""
    bound = 4*n
    result = 3*r
    if result >= bound:
        return bound
    for y, c in tails(r, 1):
        if y % 3:
            result = max(result, c.d + _max_lift(y, 2*bound))
    return min(bound, result)


def _pass(bits: _Bits, bound: int, need: int) -> tuple[int, Clock | None]:
    """Get one coarse vote or a three-out-of-five fine majority."""
    n = bits.n
    counts: Counter[Clock] = Counter()
    r = 1
    for _ in range(2*need-1):
        p = max(4, r+1)
        while p < n:
            ok, vote = _band(n, bits.window(0, p), 2, False, r, bound,
                             max_time=n+2*bound)
            if ok:
                break
            p *= 2
        else:
            return n, by_runs(bits.window(0, n), 2)
        if (vote is not None and vote.d <= bound and
                n-1 <= vote.t <= n+2*vote.d):
            counts[vote] += 1
            if counts[vote] == need:
                return p, vote
        r = p
    return r, None


def _center_range(shift: int, d: int, p: int) -> tuple[int, int]:
    """Enclose floor(2**(p+shift)/3**d), saturated at 2**(p+1)."""
    if d < 1 or p < 1:
        raise ValueError("positive exponent and precision required")
    width = p + 2*d.bit_length()+12
    lo = hi = 1
    lost = 0
    for b in bin(d)[2:]:
        factor = 3 if b == "1" else 1
        lo, hi = lo*lo*factor, hi*hi*factor
        lost *= 2
        trim = max(0, lo.bit_length()-width)
        if trim:
            lo >>= trim
            hi = -(-hi >> trim)
            lost += trim
    k = p+shift-lost
    if k < 0:
        return 0, 0
    if k >= hi.bit_length()+p+1:
        return 1 << (p+1), 1 << (p+1)
    cap = 1 << (p+1)
    return min(cap, (1 << k)//hi), min(cap, (1 << k)//lo)


def _small_template(n: int, small: Clock, r: int, prefix: int, size: int) -> int:
    """All alternatives are truncations of one normalized small-label center."""
    p = prefix.bit_length()
    for y, c in tails(r, 1):
        s, a = small.t-c.t, small.d-c.d
        if y % 3 == 0 or not 0 < a <= s:
            continue
        # The small-label pass bounds these shifts and exponents independently
        # of the possibly enormous number of initial halvings.
        shift = size+s-n
        top = (y << max(0, shift)) // ((3**a) << max(0, -shift))
        if top >> (size-p) == prefix:
            return top
    return prefix << (size-p)


def _probes(a: int, b: int, size: int) -> tuple[int, ...]:
    """Positions distinguishing a from all truncations of b, or () for more bits."""
    different = a ^ b
    if not different:
        return ()
    leading = different.bit_length()-1
    j = size-leading
    if (a >> leading) & 1:
        return (j,)
    suffix = a % (1 << leading)
    if not suffix:
        return ()
    return j, size-suffix.bit_length()+1


def _two_runs(bits: _Bits) -> Clock | None:
    n = bits.n
    r, coarse = _pass(bits, 4*n, 1)
    if r == n:
        return coarse
    threshold = r+4
    read = r
    while threshold < n:
        limit = _low_bound(n, threshold)
        fine, small = _pass(bits, limit, 3)
        if fine == n:
            return small
        read = max(read, fine)
        if coarse is None or coarse.d <= limit:
            return small
        if small is None:
            return coarse
        # A first run followed by a tail of at most r bits has dyadic
        # tail factor of denominator at most 2**(3*r).
        p = max(read, 3*r+2)
        if threshold <= p:
            threshold = max(2*threshold, p+4)
            continue
        prefix = bits.window(0, p)
        read = p
        lo, hi = _center_range(coarse.t-n, coarse.d, threshold)
        lo = max(lo-3, prefix << (threshold-p))
        hi = min(hi, ((prefix+1) << (threshold-p))-1)
        if lo > hi:
            return small
        trim = (lo ^ hi).bit_length()
        size = threshold-trim
        a = lo >> trim
        b = _small_template(n, small, r, prefix, size)
        probes = _probes(a, b, size)
        if probes:
            if all(bits(j) == ((a >> (size-j)) & 1) for j in probes):
                return coarse
            return small
        threshold *= 2
    return by_runs(bits.window(0, n), 2)


def two_runs(n: int, bit: Callable[[int], int]) -> Result:
    """At most O(log n) leading bits and two extra probes under the promise."""
    bits = _Bits(n, bit)
    return Result(_two_runs(bits), tuple(bits.read))


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("length", type=int)
    parser.add_argument("prefix", type=lambda v: int(v, 0),
                        help="leading bits including the first 1, e.g. 0x155555")
    parser.add_argument("--runs", type=int, required=True, choices=(1, 2))
    parser.add_argument("--bit", action="append", default=[], metavar="INDEX=VALUE",
                        help="extra observation, with index 1 at the leading bit")
    parser.add_argument("--check", type=lambda v: int(v, 0), metavar="X",
                        help="independently validate the complete start and promise")
    args = parser.parse_args()
    n, prefix, k = args.length, args.prefix, args.runs
    p = prefix.bit_length()
    if not 1 <= p <= n or prefix < 1:
        parser.error("require a positive prefix of at most n bits")
    extra = {}
    for entry in args.bit:
        try:
            i, b = map(int, entry.split("="))
        except ValueError:
            parser.error("expected --bit INDEX=VALUE")
        if not p < i <= n or b not in (0, 1) or extra.get(i, b) != b:
            parser.error("expected consistent bits beyond the prefix through n")
        extra[i] = b

    def bit(i: int) -> int:
        if i <= p:
            return (prefix >> (p-i)) & 1
        if i not in extra:
            parser.error(f"missing bit at position {i} (supply --bit {i}=...)")
        return extra[i]

    if args.check is not None:
        x = args.check
        if (x < 1 or x.bit_length() != n or x >> (n-p) != prefix or
                any((x >> (n-i)) & 1 != b for i, b in extra.items())):
            parser.error("the full start disagrees with the supplied digits")
        verified = by_runs(x, k)
        if verified is None:
            parser.error("the full start does not satisfy the run promise")
    result = (one_run if k == 1 else two_runs)(n, bit)
    if args.check is not None and verified != result.clock:
        raise ArithmeticError("verified clock differs from the prediction")
    c = result.clock
    if c is None:
        print("no compatible prediction")
    else:
        status = "verified" if args.check is not None else "under the run promise"
        print(f"{status}: shortcuts={c.t}, odd={c.d}, ordinary={c.time}")
    print(f"bits read={len(result.positions)}, positions={result.positions}")


if __name__ == "__main__":
    main()

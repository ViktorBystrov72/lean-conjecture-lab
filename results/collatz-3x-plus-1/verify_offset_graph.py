"""First visits by binary offset tests, without a forward Collatz loop.

Use the leading-bit guess for a cheap positive certificate. With --max-odd
also decide whether a first visit exists within the given odd count. The
default uses binary splitting. The independent --graph method can require
exponential space. See offset-graph.md.
"""

from __future__ import annotations

from argparse import ArgumentParser
from collections.abc import Iterable, Iterator
from fractions import Fraction

from verify_delay import Clock, check
from verify_marked_jump import deadline


def valuation(value: int, base: int) -> int:
    if value <= 0 or base < 2:
        raise ValueError("positive value and base >= 2 required")
    if base == 2:
        return (value & -value).bit_length() - 1
    n = 0
    while value % base == 0:
        value //= base
        n += 1
    return n


def cube_root(n: int) -> int:
    if n < 0:
        raise ValueError("nonnegative radicand required")
    lo, hi = 0, 1 << ((n.bit_length()+2)//3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def leading_guess(odd: int, bound: int | None = None) -> Clock:
    """An unverified prediction based on the length and leading bits only."""
    if odd <= 1 or odd % 2 == 0:
        raise ValueError("odd input greater than one required")
    n = odd.bit_length()
    j = cube_root(n) if bound is None else bound
    if j < 1:
        raise ValueError("positive odd-count limit required")
    precision = min(n-1, 2*j+4, (256*(2*j)**15-1).bit_length())
    top = Fraction(odd >> (n-1-precision), 1 << precision)

    def distance(d: int) -> Fraction:
        power = 3**d
        return abs(top - Fraction(1 << power.bit_length(), power))

    d = min(range(1, j+1), key=distance)
    return Clock(n + (3**d).bit_length() - 1, d)


def set_bits(value: int) -> list[int]:
    if value < 0:
        raise ValueError("nonnegative bit mask required")
    bits = []
    while value:
        low = value & -value
        bits.append(low.bit_length() - 1)
        value -= low
    return bits


def run_test(x: int, bound: int | None = None) -> Clock | None:
    """Verify the leading-bit guess on the complete input, including even x."""
    check(x, 0)
    if bound is not None and bound < 1:
        raise ValueError("positive odd-count limit required")
    shift = valuation(x, 2)
    odd = x >> shift
    if odd == 1:
        return Clock(shift, 0)
    t, d = leading_guess(odd, bound)
    power = 3**d
    c = (1 << t) - power*odd
    if c <= 0 or c.bit_count() > d*d:
        return None
    w = power.bit_length()
    bits = set_bits(c)
    starts = [bits[0]] + [b for a, b in zip(bits, bits[1:]) if b-a > w]
    if starts[0] != 0:
        return None
    used = 0
    for i, (s, end) in enumerate(zip(starts, starts[1:]+[t])):
        coef = (c >> s) % (1 << (end-s))
        remaining = valuation(coef, 3)
        run = d-used-remaining
        zeros = end-s-run
        if run < 1 or zeros < (3 if i+1 == len(starts) else 1):
            return None
        if coef != 3**remaining * (3**run - (1 << run)):
            return None
        used += run
    return Clock(t+shift, d) if used == d else None


# At layer s this is the pair (number of positions already chosen, offset).
Vertex = tuple[int, int]


def dense(slots: int, d: int, total: int) -> bool:
    """Decide Pattern(slots,d,total) by independent maps and a product tree."""
    if d < 0 or slots < d or total < 0:
        return False
    if d == 0:
        return total == 0
    powers = [3**a for a in range(d+1)]
    if powers[d] - (1 << d) > total:
        return False
    if (total + (1 << slots)) << d > powers[d] << slots:
        return False

    # Each allowed prefix w has 3**(d-a) w = total mod 2**s.
    # One inverse at full precision works at every smaller precision.
    modulus = 1 << slots
    remainders = [total*pow(powers[d-a], -1, modulus) % modulus
                  for a in range(d+1)]
    links: list[dict[Vertex, Vertex]] = []
    for s in range(slots):
        row: dict[Vertex, Vertex] = {}
        step = 1 << s
        for a in range(max(0, d-(slots-s)), min(d, s)+1):
            stop = min(total // powers[d-a], ((powers[a] << s) >> a) - step)
            for w in range(remainders[a] % step, stop + 1, step):
                digit = ((total - powers[d-a]*w) >> s) & 1
                if digit:
                    if a == d:
                        continue
                    row[a, w] = a+1, 3*w + step
                elif d-a < slots-s:
                    row[a, w] = a, w
        if not row:
            return False
        links.append(row)

    # Joining two rows filters edges whose target is absent in the next row.
    # At the final boundary only the prescribed pair (d,total) is accepted.
    while len(links) > 1:
        merged = []
        for left, right in zip(links[::2], links[1::2]):
            merged.append({u: right[v] for u, v in left.items() if v in right})
        if len(links) % 2:
            merged.append(links[-1])
        links = merged
    return links[0].get((0, 0)) == (d, total)


def pattern_graph(slots: int, d: int, total: int) -> bool:
    """Split long zero gaps, then check only offsets of bounded bit length."""
    if d < 0 or slots < d or total < 0:
        return False
    if d == 0:
        return total == 0
    if not total or total.bit_count() > d*d:
        return False
    low = valuation(total, 2)
    if low >= slots:
        return False
    slots -= low
    total >>= low
    slots = min(slots, total.bit_length())
    bits = set_bits(total)
    # These are the global cuts. Each local piece has at most d positions.
    cuts = [(i+1, j) for i, j in zip(bits, bits[1:])
            if j < slots and j-(i+1) >= 2*d*d]
    pieces = []
    origin, left = 0, d
    for r, s in cuts:
        c = (total >> origin) % (1 << (r-origin))
        rest = valuation(c, 3)
        if rest >= left:
            return False
        pieces.append((r-origin, left-rest, c // 3**rest))
        origin, left = s, rest
    pieces.append((slots-origin, left, total >> origin))
    return all(dense(*part) for part in pieces)


def split_pattern(slots: int, z: int) -> Vertex:
    """Unique (a,w) with Pattern(slots,a,w) and w = 3**a z mod 2**slots."""
    if slots < 0:
        raise ValueError("negative number of slots")
    z %= 1 << slots
    if z == 0:
        return 0, 0
    if slots == 1:
        return 1, 1
    h = slots // 2
    a, w = split_pattern(h, z)
    b, v = split_pattern(slots-h, (3**a*z-w) >> h)
    return a+b, 3**b*w+(v << h)


def block_width(d: int) -> int:
    """Whole-byte width L with 2**L > 3**d."""
    if d < 0:
        raise ValueError("negative count")
    return 8*(((3**d).bit_length()+7)//8)


def _inverse_odd(a: int, width: int) -> int:
    """Newton lifting of one reciprocal, doubling the precision per round."""
    v, bits = 1, 1
    while bits < width:
        bits = min(width, 2*bits)
        mask = (1 << bits)-1
        v = v*(2-(a & mask)*v) & mask
    return v


def _digits(total: int, width: int) -> Iterator[tuple[int, int]]:
    # Read the binary expansion only once, even when distant bits are set.
    data = total.to_bytes((total.bit_length()+7)//8, "little")
    stride = width//8
    for start in range(0, len(data), stride):
        word = int.from_bytes(data[start:start+stride], "little")
        if word:
            yield start//stride, word


def _read(slots: int, d: int, width: int, digits: dict[int, int]) -> Vertex | None:
    """Decode only the low slots bits. Return (used positions, final carry)."""
    base = 1 << width
    if not digits:
        return 0, 0
    if len(digits) > 2*d:
        return None
    # A nonzero carry can force work in an unlisted block. In the absence
    # of a carry jump directly to the next nonzero digit.
    positions = iter(digits)
    index = next(positions)
    cursor = index
    remaining, carry = d, 0
    inverse = _inverse_odd(3**d, width)
    while cursor*width < slots:
        if carry == 0:
            if index is None or index*width >= slots:
                break
            cursor = index
        word = 0
        if index == cursor:
            word = digits[cursor]
            index = next(positions, None)
        span = min(width, slots-cursor*width)
        low = word & ((1 << span)-1)
        a, w = split_pattern(span, (low-carry)*inverse)
        if a > remaining:
            return None
        remaining -= a
        carry = (carry + 3**remaining*w - low) >> span
        cursor += 1
        inverse = inverse*3**a & (base-1)
    return d-remaining, carry


def pattern_blocks(slots: int, d: int, blocks: Iterable[tuple[int, int]]) -> bool:
    """Test a sparse offset specified by nonzero (index,digit) pairs.

    Indices increase strictly and refer to base 2**block_width(d).
    Addresses may be arbitrarily large. Malformed entries are rejected.
    """
    if d < 0 or slots < d:
        return False
    width = block_width(d)
    digits: dict[int, int] = {}
    top = 0
    prev = -1
    for i, digit in blocks:
        if i <= prev or not 0 < digit < 1 << width or len(digits) >= 2*d:
            return False
        start = i*width
        if start+digit.bit_length() > slots+width:
            return False
        if start >= slots:
            top += digit << (start-slots)
        elif start+width > slots:
            top += digit >> (slots-start)
        digits[i] = digit
        prev = i
    return _read(slots, d, width, digits) == (d, top)


def pattern(slots: int, d: int, total: int) -> bool:
    """Polynomial-space decision with a sparse fallback for long offsets."""
    if d < 0 or slots < d or total < 0:
        return False
    if d == 0:
        return total == 0
    if not total or total.bit_count() > d*d:
        return False
    slots = min(slots, total.bit_length())
    width = block_width(d)
    if slots <= width:
        z = total*_inverse_odd(3**d, slots)
        return split_pattern(slots, z) == (d, total)
    return pattern_blocks(slots, d, _digits(total, width))


def at_count(x: int, d: int, *, graph: bool = False) -> Clock | None:
    """A complete decision at d, using the proved strict residue bound."""
    check(x, d)
    product = x*3**d
    t = (product-1).bit_length()
    c = (1 << t) - product
    test = pattern_graph if graph else pattern
    return Clock(t, d) if test(max(0, t-2), d, c) else None


def _finish(s: int, m: int, top: int, width: int, digits: dict[int, int]) -> Clock | None:
    pair = _read(s, m, width, digits)
    if pair is None:
        return None
    used, carry = pair
    y, rem = divmod(top+carry, 3**(m-used))
    if rem:
        raise ArithmeticError("nonintegral cut")
    tail = deadline(y, 3*m+1-used)
    if tail is None or used+tail.d > m:
        return None
    return Clock(s+tail.t, used+tail.d)


def scaled(s: int, m: int, top: int, blocks: Iterable[tuple[int, int]]) -> Clock | None:
    """Decide the budget m on x=(top*2**s-C)/3**m without expanding x.

    C is supplied as increasing nonzero digits in base 2**block_width(m).
    Require 0 <= C < 2**s and an integral x of exactly s+1 binary digits.
    A malformed description raises ValueError.
    """
    if s < 0 or m < 0:
        raise ValueError("negative length or budget")
    modulus, width = 3**m, block_width(m)
    if not modulus <= top <= 2*modulus:
        raise ValueError("top outside range")
    residue = top*pow(2, s, modulus) % modulus
    prev = -1
    digits: dict[int, int] = {}
    for i, digit in blocks:
        if (i <= prev or not 0 < digit < 1 << width
                or i*width + digit.bit_length() > s):
            raise ValueError("invalid block")
        residue = (residue - digit*pow(2, i*width, modulus)) % modulus
        if len(digits) <= 2*m:
            digits[i] = digit
        prev = i
    if residue or (top == modulus and digits) or (top == 2*modulus and not digits):
        raise ValueError("expected an integral input of the specified length")
    return _finish(s, m, top, width, digits)


def bounded(x: int, max_odd: int, *, graph: bool = False) -> Clock | None:
    """The default uses a single scaled product for the entire odd budget."""
    check(x, max_odd)
    if not graph:
        s = x.bit_length()-1
        width = block_width(max_odd)
        negative = -x*3**max_odd
        top, c = negative >> s, negative & ((1 << s)-1)
        digits = {}
        for i, v in _digits(c, width):
            if len(digits) == 2*max_odd:
                return None
            digits[i] = v
        return _finish(s, max_odd, -top, width, digits)
    for d in range(max_odd+1):
        result = at_count(x, d, graph=graph)
        if result is not None:
            return result
    return None


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("--max-odd", type=int, metavar="M",
                        help="test all counts through M")
    parser.add_argument("--graph", action="store_true",
                        help="use independent offset layers (exponential worst case)")
    args = parser.parse_args()
    check(args.x, 0 if args.max_odd is None else args.max_odd)
    if args.max_odd is None:
        result = run_test(args.x)
        if result is None:
            print("no certificate from the leading bits and run test")
            return
    else:
        result = bounded(args.x, args.max_odd, graph=args.graph)
        if result is None:
            print(f"no first visit with at most {args.max_odd} odd steps")
            return
    print(f"first visit: shortcuts={result.t}, odd={result.d}, ordinary={result.time}")


if __name__ == "__main__":
    main()

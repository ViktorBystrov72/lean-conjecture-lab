"""First visits by affine block composition, with an optional repeat test.

The budget for deadline() is in ordinary steps. The repeat test counts
shortcuts. All algorithms here terminate for every finite budget.
See marked-jump.md for the mathematical proofs and complexity model.
"""

from __future__ import annotations

from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from verify_delay import Clock, check


class Block(NamedTuple):
    value: int
    odd: int
    last_four: Clock | None
    bits: int  # earliest parity first, at bit zero; optional for long blocks


class Repeat(NamedTuple):
    entry: int       # first shortcut index on the cycle
    period: int      # least shortcut period
    ordinary_period: int
    vertex: int      # the state at entry


def _join(left: Block, right: Block, shift: int, record: bool) -> Block:
    tag = right.last_four
    if tag is None:
        tag = left.last_four
    else:
        tag = Clock(shift + tag.t, left.odd + tag.d)
    bits = left.bits | (right.bits << shift) if record else 0
    return Block(right.value, left.odd + right.odd, tag, bits)


@cache
def _small(low: int, size: int) -> Block:
    """At most nine argument bits, regardless of the original input."""
    if size == 1:
        if low & 1:
            return Block((3*low + 1) >> 1, 1, None, 1)
        return Block(low >> 1, 0, None if low & 2 else Clock(0, 0), 0)
    return _split(low, size, True)


def _split(low: int, size: int, record: bool) -> Block:
    mid = size // 2
    left = _block(low, mid, record)
    right = _block(left.value, size - mid, record)
    return _join(left, right, mid, record)


def _block(x: int, size: int, record: bool) -> Block:
    # One extra bit beyond the parity word determines the final mod-4 test.
    high, low = divmod(x, 1 << (size + 1))
    part = _small(low, size) if size <= 8 else _split(low, size, record)
    value = part.value + 2*high*3**part.odd if high else part.value
    return Block(value, part.odd, part.last_four, part.bits if record else 0)


def block(x: int, size: int, *, record: bool = False) -> Block:
    """Summarize the half-open interval of shortcut inputs [0, size)."""
    check(x, size)
    if size == 0:
        return Block(x, 0, None, 0)
    return _block(x, size, record)


def first_in_block(x: int, size: int, summary: Block) -> Clock | None:
    """First visit through size shortcuts, given block(x, size)."""
    check(x, size)
    if x == 1:
        return Clock(0, 0)
    if x == 2:
        return Clock(1, 0) if size else None
    if summary.value > 2:
        return None
    tag = summary.last_four
    if tag is None:
        raise ArithmeticError("missing last multiple of four")
    # A final 2 may be the immediate predecessor of the first 1.
    return Clock(tag.t+2, tag.d) if tag.t+2 <= size else None


def deadline(x: int, budget: int) -> Clock | None:
    """Exact first visit, or a proof of absence through this ordinary time."""
    check(x, budget)
    if (x - 1).bit_length() > budget:
        return None
    # The first 4 in the shifted orbit occurs at shortcut time t if the
    # original input first hits 1 at t. The block may overshoot the hit.
    result = block(4*x, 1 << budget.bit_length())
    if result.value > 2:
        return None
    tag = result.last_four
    if tag is None:
        raise ArithmeticError("the shifted orbit lost its initial marker")
    return tag if tag.time <= budget else None


def _matches(bits: int, length: int, end: int) -> list[int]:
    """All earlier occurrences of the last length bits via one product."""
    if not end:
        return []
    text = format(bits, f"0{end+length}b")[::-1]
    suffix = text[end:]
    size = (length.bit_length() + 7) // 8
    # Base 256**size is strictly larger than every correlation.
    zero, one = bytes(size), (1).to_bytes(size, "little")

    def packed(word: str) -> int:
        return int.from_bytes(b"".join(one if c == "1" else zero for c in word),
                              "little")

    product = packed(text) * packed(suffix[::-1])
    data = product.to_bytes((end + 2*length - 1)*size, "little")
    goal, weight = suffix.count("1"), text[:length].count("1")
    found = []
    for i in range(end):
        offset = (length - 1 + i)*size
        equal_ones = int.from_bytes(data[offset:offset+size], "little")
        if goal + weight == 2*equal_ones:
            found.append(i)
        weight += int(text[i+length]) - int(text[i])
    return found


def repeated(x: int, end: int) -> Repeat | None:
    """Return the first cycle entry and period iff a repeat occurs by end."""
    check(x, end)
    if end == 0:
        return None
    length = x.bit_length() + end
    bits = block(x, end + length, record=True).bits
    matches = _matches(bits, length, end)
    if not matches:
        return None
    last = matches[-1]
    period = end - last
    differences = (bits ^ (bits >> period)) & ((1 << last) - 1)
    entry = differences.bit_length()
    odd = ((bits >> entry) & ((1 << period) - 1)).bit_count()
    vertex = block(x, entry).value
    return Repeat(entry, period, period + odd, vertex)


def search(x: int, limit: int) -> Clock | Repeat | None:
    """Double up to a finite cap. A negative result is inconclusive globally."""
    check(x, limit)
    budget = min(limit, max(1, x.bit_length() - 1))
    while True:
        hit = deadline(x, budget)
        if hit is not None:
            return hit
        loop = repeated(x, budget)
        if loop is not None and loop.vertex > 2:
            return loop
        if budget == limit:
            return None
        budget = min(2*budget, limit)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("--budget", type=int, metavar="B",
                        help="ordinary deadline (default: 16 times the bit length)")
    parser.add_argument("--repeats", action="store_true",
                        help="also check repetition through B shortcuts by doubling")
    args = parser.parse_args()
    x = args.x
    budget = args.budget if args.budget is not None else 16*x.bit_length()
    if x < 1 or budget < 0:
        parser.error("require a positive start and a nonnegative budget")
    result = search(x, budget) if args.repeats else deadline(x, budget)
    if isinstance(result, Clock):
        print(f"first visit: shortcuts={result.t}, odd={result.d}, ordinary={result.time}")
    elif isinstance(result, Repeat):
        print(f"nontrivial cycle: vertex={result.vertex}, shortcut entry={result.entry}, "
              f"shortcut period={result.period}, ordinary period={result.ordinary_period}")
    else:
        print(f"no first visit through ordinary step {budget}")
        if args.repeats:
            print(f"no nontrivial repeat through shortcut step {budget}")


if __name__ == "__main__":
    main()

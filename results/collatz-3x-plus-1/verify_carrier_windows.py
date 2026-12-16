"""All visits to a sparse Collatz set from one affine parity transcript.

Dates are shortcut indices. A graph exit reports an exact state and clocks,
but says nothing about the future after that exit. See carrier-windows.md.
"""

from __future__ import annotations

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from typing import Iterator, NamedTuple

from verify_delay import Clock, check
from verify_marked_jump import block


@dataclass(frozen=True)
class Rate:
    """Deadline ceil((num/den)*log2(y/2**20)) for an odd input y."""
    num: int
    den: int

    def __post_init__(self) -> None:
        if not 3 <= self.den <= self.num <= 2*self.den:
            raise ValueError("require 3 <= den <= num <= 2*den")

    def lookahead(self, x: int, through: int) -> int:
        return (self.num*(x.bit_length()+through)+self.den-1)//self.den


ORIGINAL = Rate(4, 3)
CLIPPED = Rate(43, 32)
DOUBLED = Rate(6, 3)
RATES = {"4/3": ORIGINAL, "43/32": CLIPPED, "2": DOUBLED}


class Probe(NamedTuple):
    date: int
    gap: int
    value: int


class Schedule(NamedTuple):
    dates: tuple[Clock, ...]
    probes: tuple[Probe, ...]
    arrival: Clock | None
    length: int


class Visit(NamedTuple):
    clock: Clock
    value: int


class Walk(NamedTuple):
    outcome: str
    visits: tuple[Visit, ...]
    period: Clock | None


def _ln(scale: int, b: int, terms: int) -> int:
    """Lower dyadic approximation to log((b+1)/(b-1))."""
    power = b
    total = 0
    for i in range(terms):
        total += (2*scale) // ((2*i+1)*power)
        power *= b*b
    return total


@lru_cache(maxsize=16)
def _weights(bits: int) -> tuple[int, int]:
    # This many terms leave less than one unit of tail, even at b = 2.
    bound = 100000 << bits
    precision = 320 + 20*bits
    scale = 1 << precision
    terms = precision//2 + 2
    if 32*bound**16*(terms+1) >= scale:
        raise ArithmeticError("insufficient logarithm precision")
    up = 99999*_ln(scale, 3, terms)
    return up, up - 100000*_ln(scale, 2, terms)


def _gaps(word: bytes, count: int) -> list[int]:
    """First strictly larger tilted height after every queried date."""
    increments = _weights(len(word).bit_length())
    pending: list[tuple[int, int]] = []
    result = [0]*count
    height = 0
    for i, bit in enumerate(word):
        if i < count:
            pending.append((i, height))
        height += increments[bit]
        while pending and pending[-1][1] < height:
            start, _ = pending.pop()
            result[start] = i+1-start
        if i+1 >= count and not pending:
            break
    return result


def _truncate(m: int, shift: int, keep: int) -> tuple[int, int]:
    loss = max(0, m.bit_length()-keep)
    return m >> loss, shift+loss


def lower_states(x: int, word: bytes, keep: int) -> Iterator[tuple[int, int]]:
    """Lower bounds m*2**shift. Only the given parity word controls branches."""
    m, shift = _truncate(x, 0, keep)
    for bit in word:
        yield m, shift
        if shift:
            # Drop the additive half, keeping the integer dyadic part.
            m, shift = m*(1+2*bit), shift-1
        else:
            # The true endpoint is integral, so rounding up is safe here.
            m = (m*(1+2*bit) + bit + 1) >> 1
        m, shift = _truncate(m, shift, keep)


def _affine(word: bytes, start: int, size: int) -> tuple[int, int]:
    """Return (A, B) for the map y -> (Ay+B)/2**size."""
    if size == 1:
        bit = word[start]
        return 1+2*bit, bit
    mid = size//2
    a, b = _affine(word, start, mid)
    c, d = _affine(word, start+mid, size-mid)
    return a*c, b*c+(d << mid)


def restore(word: bytes) -> int:
    """The unique start in [0,2**len(word)) with these low-first parities."""
    if not word:
        return 0
    size = len(word)
    a, b = _affine(word, 0, size)
    # Newton lifting, keeping only the live low bits at each doubling.
    inverse = width = 1
    while width < size:
        width = min(2*width, size)
        mask = (1 << width)-1
        inverse = (inverse*(2-(a & mask)*inverse)) & mask
    return (-b*inverse) & ((1 << size)-1)


def transcript(x: int, length: int) -> bytes:
    """Bytes 0 and 1 in increasing time order."""
    if length == 0:
        check(x, 0)
        return b""
    bits = block(x, length, record=True).bits
    return bytes(ord(c)-48 for c in reversed(format(bits, f"0{length}b")))


def schedule(x: int, through: int, rate: Rate = ORIGINAL) -> Schedule:
    """Test every shortcut date from zero through the given index, inclusive."""
    check(x, through)
    length = through+rate.lookahead(x, through)+20
    return _from_word(x, through, transcript(x, length), rate)


def _from_word(x: int, through: int, word: bytes, rate: Rate = ORIGINAL) -> Schedule:
    """Assume a genuine transcript from x with enough parity lookahead."""
    count = through+1
    budget = rate.lookahead(x, through)
    length = len(word)
    if length < through+budget+20:
        raise ValueError("insufficient carrier lookahead")
    gaps = _gaps(word, count)
    keep = 4 + rate.num.bit_length() + count.bit_length()
    lower = lower_states(x, word[:count], keep)
    dates: list[Clock] = []
    probes: list[Probe] = []
    arrival = None
    odds = 0
    for i, (m, shift) in enumerate(lower):
        if not word[i]:
            continue
        clock = Clock(i, odds)
        odds += 1
        if arrival is None and m == 1 and shift == 0:
            arrival = clock
        gap = gaps[i]
        if not gap or gap > budget:
            dates.append(clock)
            continue
        # a = (m*2**shift)**num <= y_i**num < 2*a.
        # Compare with 2**r using only small integers until a possible tie.
        r = 20*rate.num+rate.den*(gap-1)
        power = m**rate.num
        top = power.bit_length()-1+rate.num*shift
        is_power_of_two = not (power & (power-1))
        if top > r:
            continue
        if top == r and not is_power_of_two:
            continue
        if top < r-1 or (top == r-1 and is_power_of_two):
            dates.append(clock)
            continue
        if probes and probes[-1].date+probes[-1].gap > i:
            raise ArithmeticError("overlapping border gaps")
        value = restore(word[i:i+gap+20])
        probes.append(Probe(i, gap, value))
        if value**rate.num <= 1 << r:
            dates.append(clock)
    return Schedule(tuple(dates), tuple(probes), arrival, length)


def reduce_start(x: int, rate: Rate = ORIGINAL) -> Visit:
    """The first actual visit, using a geometrically increasing horizon."""
    check(x, 0)
    n = x.bit_length()
    cap = 100010*n+32
    through = n
    while True:
        data = schedule(x, through, rate)
        if data.dates:
            clock = data.dates[0]
            y = block(x, clock.t).value
            if y > x:
                raise ArithmeticError("first visit above start")
            return Visit(clock, y)
        if through == cap:
            raise ArithmeticError("missing visit through proved bound")
        through = min(2*through, cap)


def successor(v: int, rate: Rate = ORIGINAL) -> Visit:
    """Next visit after a known nonterminal carrier state."""
    if v <= 1 or v%2 == 0:
        raise ValueError("require an odd carrier state above one")
    clock, y = reduce_start((3*v+1)//2, rate)
    return Visit(Clock(clock.t+1, clock.d+1), y)


def walk(x: int, bound: int, rate: Rate = ORIGINAL) -> Walk:
    """Stop at one, a repeated carrier state, or a carrier state above bound."""
    check(x, bound)
    here = reduce_start(x, rate)
    seen: dict[int, Clock] = {}
    visits = []
    while True:
        visits.append(here)
        clock, v = here
        if v == 1:
            return Walk("arrival", tuple(visits), None)
        if v > bound:
            return Walk("exit", tuple(visits), None)
        if v in seen:
            first = seen[v]
            period = Clock(clock.t-first.t, clock.d-first.d)
            return Walk("cycle", tuple(visits), period)
        seen[v] = clock
        delta, y = successor(v, rate)
        here = Visit(Clock(clock.t+delta.t, clock.d+delta.d), y)


def _format(v: Visit) -> str:
    clock, y = v
    return f"value={y}, shortcuts={clock.t}, odd={clock.d}, ordinary={clock.time}"


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("--through", type=int, help="test all dates through this shortcut")
    parser.add_argument("--bound", type=int, help="upper limit on graph vertices")
    parser.add_argument("--rate", choices=RATES, default="4/3", help="record deadline factor")
    parser.add_argument("--list", action="store_true", help="show each selected date")
    args = parser.parse_args()
    rate = RATES[args.rate]
    if args.x <= 0 or any(a is not None and a < 0 for a in (args.through, args.bound)):
        parser.error("require a positive input and nonnegative limits")
    if args.through is not None:
        data = schedule(args.x, args.through, rate)
        print(f"transcript length={data.length}, visits={len(data.dates)}, "
              f"border gaps={len(data.probes)}")
        if args.list:
            print("dates:", [clock.t for clock in data.dates])
            print("probes:", list(data.probes))
        if data.arrival is None:
            print(f"no first visit to one through shortcut {args.through}")
        else:
            print("first visit to one:", _format(Visit(data.arrival, 1)))
    if args.bound is None:
        print("first carrier visit:", _format(reduce_start(args.x, rate)))
        return
    graph = walk(args.x, args.bound, rate)
    print("first carrier visit:", _format(graph.visits[0]))
    if args.list:
        for v in graph.visits[1:]:
            print("next:", _format(v))
    print(f"graph outcome={graph.outcome}, visits={len(graph.visits)}")
    print("last carrier visit:", _format(graph.visits[-1]))
    if graph.period:
        print("cycle:", graph.period, "ordinary period:", graph.period.time)


if __name__ == "__main__":
    main()

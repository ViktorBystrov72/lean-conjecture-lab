"""Exact dyadic levels, orbit peaks and sparse-graph budgets from a parity word.

A horizon always counts shortcuts. The peak in ordinary time includes the
even state skipped by each odd shortcut. See carrier-windows.md.
"""

from __future__ import annotations

from argparse import ArgumentParser
from typing import NamedTuple

from verify_carrier_windows import (
    ORIGINAL, RATES, Rate, Schedule, Visit, _format, _from_word, lower_states,
    restore, transcript,
)
from verify_delay import Clock, check


class Level(NamedTuple):
    exponent: int
    exact: bool

    @property
    def above(self) -> bool:
        return self.exponent > 0 or (self.exponent == 0 and not self.exact)


class Profile(NamedTuple):
    data: Schedule
    levels: tuple[Level, ...]
    peak: Visit                         # shortcut states only
    ordinary_peak: tuple[int, int]      # ordinary date and value
    carrier_peak: Visit | None
    above: tuple[Clock, ...]            # all carrier dates strictly above base
    threshold_reads: tuple[int, ...]    # number of bits per exact read
    peak_reads: tuple[int, ...]


class Grid:
    """Compare m*2**shift with base*2**e without padding across a long gap."""

    def __init__(self, base: int):
        if base <= 0:
            raise ValueError("positive grid base required")
        self.base = base
        self.width = base.bit_length()
        self.zeros = (base & -base).bit_length()-1

    def compare(self, m: int, shift: int, e: int) -> int:
        width = m.bit_length()
        difference = width+shift-self.width-e
        if difference:
            return 1 if difference > 0 else -1
        remove = self.width-width
        top = self.base >> remove if remove > 0 else self.base << -remove
        if m == top:
            return -1 if remove > self.zeros else 0
        return 1 if m > top else -1

    def read(self, m: int, shift: int) -> Level:
        e = m.bit_length()+shift-self.width
        relation = self.compare(m, shift, e)
        return Level(e-(relation < 0), relation == 0)


def _height(horizon: int) -> int:
    w = (2*(horizon+1)).bit_length()
    return 8 + (3 if w <= 2049 else 16)*w


def _levels(grid: Grid, word: bytes, states: list[tuple[int, int]],
            h: int) -> tuple[tuple[Level, ...], tuple[int, ...]]:
    levels = []
    reads = []
    last = len(states)-1
    for i in range(last, -1, -1):
        if i < last and not word[i]:
            # All members of a chain of halvings share the same mantissa.
            level = levels[-1]
            levels.append(Level(level.exponent+1, level.exact))
            continue
        m, shift = states[i]
        low = grid.read(m, shift)
        if m.bit_length()+shift > h and (low.exact or grid.compare(
                (m << h)+m, shift-h, low.exponent+1) >= 0):
            width = m.bit_length()+shift+1
            reads.append(width)
            low = grid.read(restore(word[i:i+width]), 0)
        levels.append(low)
    return tuple(reversed(levels)), tuple(reversed(reads))


def _peaks(word: bytes, states: list[tuple[int, int]], h: int,
           dates: tuple[Clock, ...]) -> tuple[Visit, tuple[int, int], Visit | None, tuple[int, ...]]:
    """Recover only the winners in each excursion above the small-state range."""
    selected = {c.t for c in dates}
    best: list[Visit | None] = [None, None, None]  # all, odd inputs, selected
    pending: list[tuple[tuple[int, int], Clock, int] | None] = [None, None, None]
    reads = []
    last = len(states)-1

    def update(index: int, clock: Clock, value: int) -> None:
        prev = best[index]
        if prev is None or prev.value < value:
            best[index] = Visit(clock, value)

    def flush() -> None:
        values = {}
        for index, candidate in enumerate(pending):
            if candidate is None:
                continue
            _, clock, width = candidate
            if clock.t not in values:
                reads.append(width)
                values[clock.t] = restore(word[clock.t:clock.t+width])
            update(index, clock, values[clock.t])
            pending[index] = None

    odds = 0
    for i, (m, shift) in enumerate(states):
        clock = Clock(i, odds)
        odds += word[i]
        width = m.bit_length()+shift
        masks = (True, i < last and bool(word[i]), i in selected)
        if width <= h:
            flush()
            for index, keep in enumerate(masks):
                if keep:
                    update(index, clock, m << shift)
            continue
        # At a fixed total width, compare normalized significands.
        key = (width, m << (max(0, h + 8 + len(states).bit_length() - m.bit_length())))
        for index, keep in enumerate(masks):
            previous = pending[index]
            if keep and (previous is None or previous[0] < key):
                pending[index] = key, clock, width+1
    flush()
    peak, odd, carrier = best
    if peak is None:
        raise ArithmeticError("empty orbit")
    ordinary = (peak.clock.time, peak.value)
    if odd is not None and 3*odd.value+1 >= ordinary[1]:
        other = (odd.clock.time+1, 3*odd.value+1)
        if other[1] > ordinary[1] or other[0] < ordinary[0]:
            ordinary = other
    return peak, ordinary, carrier, tuple(reads)


def profile(x: int, through: int, base: int, rate: Rate = ORIGINAL) -> Profile:
    """All dyadic levels relative to base and the earliest peaks through B."""
    check(x, through)
    grid = Grid(base)
    length = through + rate.lookahead(x, through) + 20
    word = transcript(x, length)
    data = _from_word(x, through, word, rate)
    h = _height(through)
    keep = h+8+(through+1).bit_length()
    states = list(lower_states(x, word[:through+1], keep))
    levels, reads = _levels(grid, word, states, h)
    peak, ordinary, carrier, peak_reads = _peaks(word, states, h, data.dates)
    above = tuple(c for c in data.dates if levels[c.t].above)
    return Profile(data, levels, peak, ordinary, carrier, above, reads, peak_reads)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("--through", required=True, type=int)
    parser.add_argument("--base", type=int, help="positive grid base, default x")
    parser.add_argument("--rate", choices=RATES, default="4/3", help="record deadline factor")
    parser.add_argument("--list", action="store_true", help="show all levels")
    args = parser.parse_args()
    base = args.x if args.base is None else args.base
    if min(args.x, base) < 1 or args.through < 0:
        parser.error("require positive start and base, nonnegative horizon")
    result = profile(args.x, args.through, base, RATES[args.rate])
    print(f"transcript length={result.data.length}, carrier dates={len(result.data.dates)}, "
          f"above base={len(result.above)}")
    print("shortcut peak:", _format(result.peak))
    print(f"ordinary peak: step={result.ordinary_peak[0]}, value={result.ordinary_peak[1]}")
    if result.carrier_peak is not None:
        print("carrier peak:", _format(result.carrier_peak))
    print("first graph exit:", result.above[0] if result.above else "none through horizon")
    print("first strict drop below base:",
          next((i for i, p in enumerate(result.levels) if p.exponent < 0), None))
    print("arrival:", result.data.arrival)
    print("threshold read widths:", list(result.threshold_reads))
    print("peak read widths:", list(result.peak_reads))
    if args.list:
        print("levels:", [str(p.exponent)+("=" if p.exact else "") for p in result.levels])


if __name__ == "__main__":
    main()

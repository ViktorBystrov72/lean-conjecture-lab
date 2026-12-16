"""High-prefix decoding under an odd-input budget, see odd-budget.md.

The first argument is the bit length of the unknown positive start.
The prefix is supplied most significant bit first. With --state or --tail
the promise concerns only the first n-1 shortcuts. The default promises
a first visit to 1 within the odd budget. The high bits alone do not
certify either promise.
"""

from __future__ import annotations

from argparse import ArgumentParser
from collections import Counter
from collections.abc import Callable, Iterator
from math import prod
from typing import NamedTuple

from verify_delay import Clock
from verify_marked_jump import block, deadline


class State(NamedTuple):
    value: int
    odd: int
    bits: int


class Prediction(NamedTuple):
    clock: Clock
    bits: int


def _check(n: int, prefix: int, budget: int) -> None:
    if not (n > 0 and 0 < prefix and prefix.bit_length() <= n and budget >= 0):
        raise ValueError("require a positive length, a nonempty prefix of at "
                         "most that length and a nonnegative odd budget")


def _top(prefix: int, bits: int) -> int:
    return prefix >> (prefix.bit_length() - bits)


def limit(budget: int) -> int:
    """Sufficient number of leading bits before taking the minimum with n."""
    if budget < 0:
        raise ValueError("negative odd budget")
    bound = prod(1 + 3**i for i in range(budget)) << (2*budget)
    return 1 + (bound-1).bit_length()


def _whole(x: int, budget: int) -> State | None:
    part = block(x, x.bit_length()-1)
    return State(part.value, part.odd, x.bit_length()) if part.odd <= budget else None


def _rows(w: int, budget: int) -> Iterator[tuple[int, int, int]]:
    """Surviving (row, endpoint, total odd count), in increasing row order."""
    r = w.bit_length()-1
    if r < 3*budget:
        raise ValueError("insufficient precision for all rows")
    numerator = w
    for a in range(budget+1):
        y = 1 + ((numerator-1) >> (3*a))
        numerator *= 3
        if a and y % 3 == 0:
            continue
        part = block(y, r-3*a)
        if a + part.odd <= budget:
            yield a, part.value, a + part.odd


def _trial(w: int, budget: int, sufficient: bool) -> State | None:
    rows = _rows(w, budget)
    first = next(rows, None)
    if first is None:
        return None
    _, z, u = first
    if not sufficient and any((v, b) != (z, u) for _, v, b in rows):
        return None
    return State(z, u, w.bit_length())


def query(n: int, budget: int, bit: Callable[[int], int]) -> State | None:
    """Query a consecutive prefix. Indices are one-based, from the left.

    Return the state and odd count at n-1 if the count is at most budget.
    Outside this promise the result can be arbitrary. A missing bit can be
    signalled with IndexError. No virtual shifts of size n are constructed.
    """
    if n <= 0 or budget < 0:
        raise ValueError("require a positive length and nonnegative budget")
    p = min(3*budget+1, n)
    w = have = 0
    stop = None
    while True:
        new = []
        for i in range(have+1, p+1):
            v = bit(i)
            if v not in (0, 1) or (i == 1 and not v):
                raise ValueError("invalid input digit or leading zero")
            new.append("1" if v else "0")
        w = (w << (p-have)) + int("".join(new), 2)
        have = p
        if p == n:
            return _whole(w, budget)
        # On the first trial only M=0 or 1 can meet the product bound.
        if stop is None and budget <= 1:
            stop = limit(budget)
        done = stop is not None and p >= stop
        result = _trial(w, budget, done)
        if result is not None or done:
            return result
        if stop is None:
            stop = limit(budget)
        p = min(2*p, n, stop)


def state(n: int, prefix: int, budget: int) -> State | None:
    """As in query, with any additional supplied precision tried on failure."""
    _check(n, prefix, budget)
    p = prefix.bit_length()

    def bit(i: int) -> int:
        if i > p:
            raise IndexError
        return (prefix >> (p-i)) & 1

    try:
        return query(n, budget, bit)
    except IndexError:
        if p < 3*budget+1:
            return None
        return _trial(prefix, budget, False)


def predict(n: int, prefix: int, budget: int) -> Prediction | None:
    """Exact clocks under the promise of a first visit with at most budget odds."""
    pair = state(n, prefix, budget)
    if pair is None:
        return None
    tail = deadline(pair.value, 3*budget+1-pair.odd)
    if tail is None or tail.d + pair.odd > budget:
        return None
    return Prediction(Clock(n-1+tail.t, pair.odd+tail.d), pair.bits)


def continue_to_one(n: int, prefix: int, budget: int, tail_budget: int) -> Prediction | None:
    """Promise only through n-1. Search the small remaining start for a finite time."""
    if tail_budget < 0:
        raise ValueError("negative ordinary tail budget")
    pair = state(n, prefix, budget)
    if pair is None:
        return None
    tail = deadline(pair.value, tail_budget)
    if tail is None:
        return None
    return Prediction(Clock(n-1+tail.t, pair.odd+tail.d), pair.bits)


def majority(n: int, prefix: int, budget: int) -> State | None:
    """Reference implementation of the independent guard-window proof."""
    _check(n, prefix, budget)
    scale = 3**budget
    length = scale.bit_length()+1
    horizon = (2*budget+1)*length
    p = min(n, horizon+1)
    if prefix.bit_length() < p:
        return None
    w = _top(prefix, p)
    if p == n:
        return _whole(w, budget)
    votes = Counter()
    for cut in range(length, horizon+1, length):
        y = 1 + ((scale*w-1) >> cut)
        a = budget
        while a and y % 3 == 0:
            y //= 3
            a -= 1
        part = block(y, horizon-cut)
        votes[part.value, a+part.odd] += 1
    (z, u), count = votes.most_common(1)[0]
    return State(z, u, p) if count > budget and u <= budget else None


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("length", type=int)
    parser.add_argument("prefix", type=lambda v: int(v, 0), help="binary, hex or decimal")
    parser.add_argument("--budget", required=True, type=int, help="maximum odd count")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--state", action="store_true", help="predict the pair at length-1")
    mode.add_argument("--tail", type=int, metavar="D",
                      help="bound odds only through length-1, try D more ordinary steps")
    parser.add_argument("--check", type=lambda v: int(v, 0), metavar="X",
                        help="also check the promise against the complete start")
    args = parser.parse_args()
    n, w, m, x = args.length, args.prefix, args.budget, args.check
    try:
        _check(n, w, m)
        if args.tail is not None and args.tail < 0:
            raise ValueError("negative ordinary tail budget")
    except ValueError as error:
        parser.error(str(error))
    if x is not None and (x <= 0 or x.bit_length() != n or _top(x, w.bit_length()) != w):
        parser.error("the full start disagrees with the supplied digits")
    if x is not None:
        if args.state or args.tail is not None:
            full = _whole(x, m)
        else:
            full = deadline(x, n+3*m)
            if full is not None and full.d > m:
                full = None
        if full is None:
            parser.error("the full start violates the selected odd budget")
    if args.tail is not None:
        result = continue_to_one(n, w, m, args.tail)
        if x is not None:
            full = deadline(x, n-1+m+args.tail)
    else:
        result = state(n, w, m) if args.state else predict(n, w, m)
    if result is None:
        print("no prediction from this prefix and promise")
        return
    if isinstance(result, State):
        if x is not None and result[:2] != full[:2]:
            raise ArithmeticError("wrong endpoint")
        answer = f"at shortcut {n-1}: value={result.value}, odd={result.odd}"
    else:
        if x is not None and result.clock != full:
            raise ArithmeticError("wrong first visit")
        clock = result.clock
        answer = f"shortcuts={clock.t}, odd={clock.d}, ordinary={clock.time}"
    print(("verified: " if x is not None else "under the odd budget: ") + answer)
    print(f"bits read={result.bits}")


if __name__ == "__main__":
    main()

"""Recognize minimal obstructions and certify first arrivals from leading digits."""

from __future__ import annotations

from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from typing import Iterator, NamedTuple

from verify_delay import check
from verify_joint import ternary
from verify_trits import observations


def records(limit: int) -> Iterator[int]:
    """Strict lower records of 2^q / 3^floor(log_3(2^q)), starting at q=1."""
    if limit < 0:
        raise ValueError("negative length")
    # At length q compare the current ternary scale to the record scale
    # shifted left by the number of elapsed steps since its record.
    best, scale = 0, 1
    for q in range(1, limit + 1):
        if 3*scale <= 1 << q:
            scale *= 3
        if not best or best << 1 < scale:
            yield q
            best = scale
        else:
            best <<= 1


@lru_cache(maxsize=32)
def signature(q: int) -> str:
    """The only candidate word for a record length above one."""
    if q < 2 or q not in records(q):
        raise ValueError("require a record length above one")
    power = 1
    word = []
    for j in range(1, q):
        if 3*power <= 1 << j:
            power *= 3
            word.append("1")
        else:
            word.append("2")
    return "".join(word) + "2"


class Forecast(NamedTuple):
    time: int
    last: int
    start: int
    length: int


def forecast(x: int, budget: int) -> Forecast | None:
    """Return a certified ordinary time from observations through budget.

    last is the index of the last reading used. The exceptional starts need
    no readings and have last=-1. A missing match leaves convergence open.
    """
    check(x, budget)
    if x in (1, 2, 4):
        return Forecast(x.bit_length()-1, -1, 0, 0)
    height = ternary(x)
    tail = ""
    twos = 0
    patterns = {q: signature(q) for q in (5, 8, 27, 46)}
    for j, digit in enumerate(observations(x, budget)):
        tail = (tail + str(digit))[-62:]
        twos += int(digit == 2)
        for q, offset, value in ((46, 50, 82), (46, 61, 100),
                                 (27, 26, 51), (8, 7, 12), (5, 4, 4)):
            s = j - offset
            if s < 0 or not tail.startswith(patterns[q], -offset-1):
                continue
            if q == 46:
                if offset == 50 and digit != 2:
                    continue
                if offset == 61 and digit == 1:
                    value = 144
            before = twos - tail.count("2", -offset-1)
            return Forecast(2*s + value - height - before, j, s, q)
    return None


def minima(q: int) -> Iterator[tuple[int, int]]:
    """Overestimate all possible (index, minimum) pairs by narrow intervals."""
    word = signature(q)
    power = 1 << q
    scale = 3**(word.count("1")+1)
    cap = min((q*power-1) // (3*(power-scale)), (16*q**16-1)//3)
    weight = 1
    for i, digit in enumerate(word):
        place = 1
        while place <= cap:
            center = 3*place*weight
            low = max(place, (center >> i) + 1 - (q-i))
            high = min(cap, 3*place-1, (3*center + (i << i) - 1) // (3 << i))
            for m in range(low, high+1):
                yield i, m
            place *= 3
        if digit == "1":
            weight *= 3


def _prefixes(word: str, i: int, m: int) -> Iterator[int]:
    powers = [1]
    for digit in word[:i]:
        powers.append(powers[-1] * (3 if digit == "1" else 1))
    stack = [(i, m)]
    while stack:
        j, y = stack.pop()
        if not j:
            yield y
            continue
        center = 3**(ternary(y)+1) * powers[j]
        if ((y+1) << j) >= center + 3**j or (3*m-j)*(y << j) >= 3*m*center:
            continue
        parents = (2*y, (2*y-1)//3) if y % 3 == 2 else (2*y,)
        for v in parents:
            if v >= m and v // 3**ternary(v) == int(word[j-1]):
                stack.append((j-1, v))


def realizations(q: int) -> Iterator[tuple[int, int, int, int]]:
    """Yield (source, index, minimum, exit) for every minimizing position.

    A source may occur more than once. The reverse search can be exponential.
    """
    word = signature(q)
    for i, m in minima(q):
        y = m
        for digit in word[i:]:
            if y < m or y // 3**ternary(y) != int(digit):
                break
            y = (3*y+1)//2 if y % 2 else y//2
        else:
            for x in _prefixes(word, i, m):
                yield x, i, m, y


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", nargs="*", type=int)
    parser.add_argument("--budget", type=int, default=500)
    parser.add_argument("--records", type=int)
    parser.add_argument("--enumerate", type=int, choices=[5, 8, 27, 46])
    args = parser.parse_args()
    if args.records is not None:
        print(*records(args.records))
    if args.enumerate is not None:
        q = args.enumerate
        table = Counter()
        sources = {}
        for x, i, m, y in realizations(q):
            table[i, m, y] += 1
            sources[x] = y
        print("word", signature(q))
        print("positions", sorted(table.items()))
        print("distinct starts", len(sources), "by exit", sorted(Counter(sources.values()).items()))
    for x in args.x:
        answer = forecast(x, args.budget)
        print(x, answer if answer is not None else "pending")


if __name__ == "__main__":
    main()

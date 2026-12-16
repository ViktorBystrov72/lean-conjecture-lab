"""Exact finite checks for the difference expansion in Disk.tex.

Column powers use up capacity before any row is placed. We set Lambda
to one throughout: the two sides of each identity scale by the same power.
The disk certificate is a separate program, zerofree.py.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import factorial, prod
from typing import NamedTuple


@cache
def count(k, rows, powers=()):
    """Count assignments, forgetting occupied columns left of the next row."""
    used = Counter(powers)
    if any(v > 2 for v in used.values()):
        return 0
    if not rows:
        return 1
    i, *rest = rows
    cut = rest[0] if rest else i
    total = 0
    for c in range(i, i + k + 1):
        if used[c] < 2:
            keep = tuple(sorted(j for j in powers + (c,) if j >= cut))
            total += count(k, tuple(rest), keep)
    return total


def check_cavity(k, rows, powers):
    """Removing the test row and forbidding c gives the child messages."""
    used = Counter(powers)
    for i in rows:
        rest = tuple(j for j in rows if j != i)
        result = 0
        for c in range(i, i + k + 1):
            if used[c] == 2:
                continue
            blocked = powers + (c,) * (2 - used[c])
            eligible = [j for j in rest if j <= c <= j + k]

            def x(remove):
                child = tuple(j for j in rest if j not in remove)
                return Fraction(count(k, child, blocked), count(k, rest, blocked))

            s = sum((x([j]) for j in eligible), Fraction())
            t = sum(x(pair) for pair in combinations(eligible, 2))
            result += 1 / (1 + s) if used[c] else (1 + s) / (1 + s + t)
        assert result == Fraction(count(k, rows, powers), count(k, rest, powers))


class Mark(NamedTuple):
    holes: tuple = ()
    powers: tuple = ()
    extra: tuple = ()

    def shift(self):
        return Mark(*(tuple(i + 1 for i in entries) for entries in self))


@cache
def partitions(items):
    if not items:
        return ((),)
    out = []
    first = items[:1]
    for blocks in partitions(items[1:]):
        out.append((first,) + blocks)
        for i, block in enumerate(blocks):
            out.append(blocks[:i] + (first + block,) + blocks[i + 1:])
    return tuple(out)


def sign(blocks):
    return (-1) ** (len(blocks) - 1) * factorial(len(blocks) - 1)


@cache
def moment(k, n, marks):
    rows = tuple(range(1, n + 1))
    holes = [i for m in marks for i in m.holes]
    extra = [i for m in marks for i in m.extra]
    assert len(set(holes)) == len(holes) and set(holes) <= set(rows)
    assert len(set(extra)) == len(extra) and all(i > n for i in extra)
    active = tuple(i for i in rows if i not in holes) + tuple(sorted(extra))
    powers = tuple(sorted(c for m in marks for c in m.powers))
    return Fraction(count(k, active, powers), count(k, rows))


@cache
def cumulant(k, n, marks):
    return sum(sign(p) * prod(moment(k, n, b) for b in p) for p in partitions(marks))


def moves(k, n, mark):
    """Terms of X^+ - X on a fixed base, in the order used in the note."""
    holes, powers, extra = mark
    w = k + 1
    if extra:
        (i,) = extra
        yield 1, Mark(powers=(i + w,))
        yield -1, Mark(powers=(i,))
        return
    for j, i in enumerate(holes):
        omitted = holes[: j + 1] + tuple(x + 1 for x in holes[j:])
        for coeff, column in ((1, i), (-1, i + w)):
            yield coeff, Mark(omitted, mark.shift().powers + (column,))
    for c, v in Counter(powers).items():
        others = tuple(x + (x > c) for x in powers if x != c)
        choices = [(i, a) for i, a in ((c - k, c), (c + 1, c + 1))
                   if 1 <= i <= n and i not in holes]
        for size in (1, 2):
            for selected in combinations(choices, size):
                omit = holes + tuple(i for i, _ in selected)
                fixed = others + tuple(a for _, a in selected)
                for coeff, dest in ((1, c + 1), (-1, c)):
                    yield (-1) ** (size + 1) * coeff, Mark(omit, fixed + (dest,) * v)


def check_difference(k, n, marks):
    """Check both parts of the difference, including nonsingleton blocks."""
    moved = tuple(m.shift() for m in marks)
    a = Mark(extra=(n + 1,))
    u = moment(k, n, (a,))
    addition = sum(sign(p) * prod(cumulant(k, n, (a,) + b) / u for b in p)
                   for p in partitions(moved))
    assert cumulant(k, n + 1, moved) - cumulant(k, n, moved) == addition
    for i, mark in enumerate(marks):
        def evaluate(m):
            return cumulant(k, n, marks[:i] + (m,) + moved[i + 1:])

        assert evaluate(mark.shift()) - evaluate(mark) == sum(
            coeff * evaluate(child) for coeff, child in moves(k, n, mark)
        )


def grouped(k, rows, pairs, blocked=()):
    """Sum by the sets of rows assigned to each pair, before taking signs."""
    if not pairs:
        return count(k, rows, blocked)
    c = pairs[0]
    eligible = [i for i in rows if i <= c + 1 and i + k >= c]
    total = 0
    for size in (1, 2):
        for selected in combinations(eligible, size):
            options = [[x for x in (c, c + 1) if i <= x <= i + k] for i in selected]
            weight = sum((len(set(a)) == size) - (c not in a) for a in product(*options))
            assert weight in (0, 1)
            if weight:
                rest = tuple(i for i in rows if i not in selected)
                total += grouped(k, rest, pairs[1:], blocked + (c, c, c + 1, c + 1))
    return total


def check_chain(k, h):
    """Compare direct expansion of the first boundary term with pair grouping."""
    w = k + 1
    holes = {1} | {r * w + b for r in range(1, h) for b in (0, 1)}
    rows = tuple(i for i in range(1, h * k + 1) if i not in holes)
    pairs = tuple(r * w + r - 1 for r in range(1, h + 1))
    signed = 0
    for bits in product((0, 1), repeat=h):
        powers = tuple(x for c, b in zip(pairs, bits) for x in (c, c + b))
        signed += (-1) ** (h - sum(bits)) * count(k, rows, powers)
    assert signed == grouped(k, rows, pairs) >= 0
    # For narrow examples the last pair can lie beyond the last window.
    assert (signed > 0) == (pairs[-1] <= h * k + k)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this check with assertions enabled.")
    for k in (3, 4, 5):
        for rows in ((1, 2, 3, 4), (1, 3, 5), (2, 3, 4, 6)):
            for powers in ((), (2,), (3, 3), (3, 4, 4)):
                check_cavity(k, rows, powers)
        n = k + 3
        # The three marks use disjoint increasing residues modulo k+1.
        for marks in product(
            (Mark((3,)), Mark(powers=(3,)), Mark(extra=(n + 1,))),
            (Mark((4,), (4, 4)), Mark(powers=(4,)), Mark(extra=(n + 2,))),
            (Mark((5,), (5,)), Mark(powers=(n + 3,)), Mark(extra=(n + 3,))),
        ):
            check_difference(k, n, marks)
        for mark in (Mark((1, 2), (2, 3)), Mark((3,), (k + 1, k + 1, k + 2))):
            check_difference(k, n, (mark,))
        for h in (1, 2, 3):
            check_chain(k, h)
        print(f"k={k} insertion, cumulants, mark moves and pair grouping PASS")

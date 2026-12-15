"""Dyadic minima, optimal inverse clocks and odd candidate classes.

Time and memory are exponential in odd depth. The window length has no
effect on the number of classes processed. All comparisons are exact.
"""

from __future__ import annotations

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from typing import Iterator, NamedTuple

from verify_delay import check
from verify_linear_scan import grow


class Entry(NamedTuple):
    time: int
    numerator: int  # correction V = numerator / 2^time
    cost: int       # least time, which can use another path
    parent: int
    gap: int

    def source(self, depth: int, target: int) -> int:
        """Odd optimizer, for a target in this entry's ternary class."""
        x, rem = divmod((target << self.time) - self.numerator, 3**depth)
        if rem or x < 1 or not x % 2:
            raise ValueError("incompatible target")
        return x

    def progression(self, depth: int, v: int) -> tuple[int, int]:
        """Least positive member and common difference."""
        z = v if v % 2 else v + 3**depth
        return self.source(depth, z), 1 << (self.time+1)


Table = dict[int, Entry]
ROOT = Entry(0, 0, 0, 0, 0)


def advance(depth: int, previous: Table) -> Table:
    """Build the row for positive depth, starting with {0: ROOT}."""
    if depth < 1:
        raise ValueError("positive depth required")
    modulus = 3**(depth-1)
    budget = 4*depth
    row = {}
    for v in range(1, 3*modulus):
        if not v % 3:
            continue
        best = None
        maximum = -1
        fastest = budget+1
        # 2^g v = 1 (mod 3) determines the parity of g.
        for g in range(1 if v % 3 == 2 else 2, budget+1, 2):
            u = (((v << g)-1)//3) % modulus
            if u not in previous:
                continue
            p = previous[u]
            fastest = min(fastest, g+p.cost)
            t = g+p.time
            if t > budget:
                continue
            num = (1 << p.time) + 3*p.numerator
            score = num << (budget-t)
            if score > maximum:
                maximum = score
                best = (t, num, u, g)
        if best is None:
            raise ArithmeticError("no optimizer within the proved bound")
        t, num, u, g = best
        row[v] = Entry(t, num, fastest, u, g)
    return row


def rows(depth: int) -> Iterator[Table]:
    check(1, depth)
    row = {0: ROOT}
    yield row
    for d in range(1, depth+1):
        row = advance(d, row)
        yield row


def table(depth: int) -> Table:
    for result in rows(depth):
        pass
    return result


def widths(previous: Table, row: Table) -> dict[int, int]:
    """Check the full lists, including parents with no children."""
    children = {v: [] for v in previous}
    for entry in row.values():
        children[entry.parent].append(entry.gap)
        if entry.time != previous[entry.parent].time + entry.gap:
            raise ArithmeticError("clock mismatch")
    for gaps in children.values():
        if len(gaps) % 2 or sorted(gaps) != list(range(1, len(gaps)+1)):
            raise ArithmeticError("invalid list of admissible gaps")
    return {v: len(gaps) for v, gaps in children.items()}


def density(row: Table) -> Fraction:
    by_time = Counter(e.time for e in row.values())
    return sum((Fraction(n, 1 << t) for t, n in by_time.items()), Fraction())


def stats(row: Table) -> tuple[int, int, int, int, int, Fraction]:
    return (len(row), max(e.cost for e in row.values()),
            max(e.time for e in row.values()),
            max(e.time-e.cost for e in row.values()),
            sum(e.time > e.cost for e in row.values()), density(row))


def minimum(n: int, d: int, row: Table) -> Fraction:
    """Least y/2^k over all k with F^d(y) = 2^k F^d(n)."""
    check(n, d)
    z = n
    for _ in range(d):
        z = grow(z)
    t = (z & -z).bit_length()-1
    z >>= t
    e = row[z % 3**d]
    return Fraction(e.source(d, z) << t, 1 << e.time)


def window(d: int, row: Table, start: int, length: int) -> int:
    """Count surviving odd starts in [start, start+length)."""
    if min(d, start, length) < 0:
        raise ValueError("negative index or length")
    total = 0
    for v, e in row.items():
        a, step = e.progression(d, v)
        total += (start+length-1-a)//step - (start-1-a)//step
    return total


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("depth", type=int)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--minimum", type=int, nargs="+", metavar="N")
    mode.add_argument("--window", type=int, nargs=2, metavar=("START", "LENGTH"))
    mode.add_argument("--residue", type=int, metavar="V")
    args = parser.parse_args()
    d = args.depth
    if args.minimum is not None:
        row = table(d)
        for n in args.minimum:
            value = minimum(n, d, row)
            print(n, value, "drop" if value < n else "retained")
    elif args.window is not None:
        print(window(d, table(d), *args.window))
    elif args.residue is not None:
        row = table(d)
        v = args.residue
        if v not in row:
            parser.error("residue absent from this row")
        e = row[v]
        print(e)
        print("first, step", *e.progression(d, v))
        print("allowed gaps", widths(row, advance(d+1, row))[v])
    else:
        print("d classes fastest_max optimal_max precision excess density")
        previous = None
        for i, row in enumerate(rows(d)):
            if previous is not None:
                widths(previous, row)
                print(i, *stats(row))
            previous = row


if __name__ == "__main__":
    main()

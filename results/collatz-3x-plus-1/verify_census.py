"""Exact counts for a shortcut time, odd count, target and optional source class.

The running time is exponential in the number of ternary digits d+n.
For fixed d,n the Newton formula needs only a single period of data.
"""

from __future__ import annotations

from argparse import ArgumentParser
from math import comb


def _require(*values: int) -> None:
    if min(values) < 0:
        raise ValueError("the time, counts, target and residues must be nonnegative")


def span(n: int, d: int) -> int:
    _require(n, d)
    return 2 * 3**max(0, n + d - 1)


def snapshots(times: set[int], d: int, y: int, n: int = 0, a: int = 0) -> dict[int, list[int]]:
    """Direct recurrence for the counts through degree d at the given times.

    At degree j the vector is indexed by the target modulo 3**(n+j).
    Descending updates use only the previous time. No starts are enumerated.
    """
    _require(d, y, n, a, *times)
    if not times:
        return {}
    modulus = 3**n
    rows = [[0] * (modulus * 3**j) for j in range(d + 1)]
    rows[0][a % modulus] = 1
    out = {}
    for k in range(max(times) + 1):
        if k:
            for j in range(min(k, d), 0, -1):
                same, prev = rows[j], rows[j - 1]
                width = len(same)
                row = [same[(2 * v) % width] for v in range(width)]
                for v in range(2, width, 3):
                    row[v] += prev[(2 * (v // 3) + 1) % len(prev)]
                rows[j] = row
            if n:
                rows[0] = [rows[0][(2 * v) % modulus] for v in range(modulus)]
        if k in times:
            out[k] = [row[y % len(row)] for row in rows]
    return out


def _quotient(numerator: int, denominator: int) -> int:
    q, r = divmod(numerator, denominator)
    if r or q < 0:
        raise ArithmeticError("expected an exact nonnegative quotient")
    return q


def size(k: int, d: int, y: int = 4) -> int:
    """Number of starts with shortcut labels (k,d) to target y."""
    _require(k, d, y)
    if not d:
        return 1
    if k < d or not y % 3:
        return 0
    h = span(0, d)
    if k <= h:
        return snapshots({k}, d, y)[k][d]
    q, r = divmod(k, h)
    rows = snapshots({r, h}, d, y)
    coeff = [_quotient(rows[h][d - b], 3**b) for b in range(d)]
    table = [comb(r, b) for b in range(d)]
    result = rows[r][d]
    for i in range(min(d, q)):
        result += comb(q, i + 1) * sum(c * m for c, m in zip(coeff, table))
        table = [sum(table[j] * comb(h, b - j) for j in range(i, b))
                 for b in range(d)]
    return result


def cell(k: int, d: int, y: int, n: int, a: int) -> int:
    """The same count restricted to starts congruent to a modulo 3**n."""
    _require(k, d, y, n, a)
    m = 3**n
    if not n:
        return size(k, d, y)
    if not d:
        return int(pow(2, k, m) * y % m == a % m)
    if k < d or not y % 3:
        return 0
    r = k % span(n, d)
    if r < d:
        return _quotient(size(k, d, y), m)
    remainder = snapshots({r}, d, y, n, a)[r][d]
    if k == r:
        return remainder
    return remainder + _quotient(size(k, d, y) - size(r, d, y), m)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, help="shortcut steps to the target")
    parser.add_argument("d", type=int, help="odd inputs")
    parser.add_argument("--target", type=int, default=4)
    parser.add_argument("--digits", type=int, default=0, help="ternary digits of the start")
    parser.add_argument("--residue", type=int, default=0)
    args = parser.parse_args()
    k, d, y, n, a = args.k, args.d, args.target, args.digits, args.residue
    total = size(k, d, y)
    print(f"A({k}, {d}, {y}) = {total}")
    if n:
        print(f"starts congruent to {a} modulo {3**n} = {cell(k, d, y, n, a)}")
    if y == 4:
        print(f"first visit after {k + 2} shortcuts or {k + d + 2} ordinary steps")


if __name__ == "__main__":
    main()

"""Evaluate the integer descent test from descent-sieve.md.

The forward path counts cost O(N^2) integer operations. Actual trajectories
are only needed in blocks j < min(k, t). This part can take exponential time.
"""

from __future__ import annotations

from argparse import ArgumentParser
from typing import NamedTuple


def counts(n: int) -> list[int]:
    """Count prefixes with 3^d >= 2^j at every position j, including zero."""
    if n < 0:
        raise ValueError("negative length")
    row = [1]
    result = [1]
    d = 0
    three = 1
    for j in range(1, n + 1):
        if three < 1 << j:
            d += 1
            three *= 3
        row.append(0)
        for u in range(j, d - 1, -1):
            row[u] += row[u - 1]
        row[d - 1] = 0
        result.append(sum(row))
    return result


def survivors(k: int, t: int) -> list[int]:
    """Count x > 1 with no strict drop through t in each of the first k blocks."""
    if min(k, t) < 0:
        raise ValueError("negative size or time")
    result = [0] * k
    if k <= 1:
        return result

    # For j >= t a block contains exactly 2^(j-t) whole periods.
    if t < k:
        h = counts(t)[-1]
        for j in range(max(1, t), k):
            result[j] = h << (j - t)

    # Lift a safe residue r modulo width = 2^j. Store y = T^j(r)
    # and three = 3^(number of odd inputs). Adding width adds three
    # to y. The same identity yields both children for the next level.
    stack = [(0, 1, 0, 0, 1)]
    while stack:
        j, width, r, y, three = stack.pop()
        if j:
            start = width + r
            z = y + three
            for _ in range(t - j):
                z = (3 * z + 1) // 2 if z & 1 else z // 2
                if z < start:
                    break
            else:
                result[j] += 1
        if j + 1 >= min(k, t):
            continue
        for s, endpoint in ((r, y), (width + r, three + y)):
            v = three
            if endpoint & 1:
                v *= 3
                endpoint = 3 * endpoint + 1
            if v >= 2 * width:
                stack.append((j + 1, 2 * width, s, endpoint // 2, v))
    return result


class Certificate(NamedTuple):
    units: int
    denominator: int
    b: int | None

    def last(self) -> int:
        """Largest start certified by the strict test, or zero if it fails."""
        return 0 if self.b is None else (1 << (self.b + 1)) - 1


def evaluate(k: int, n: int, t: int) -> Certificate:
    """Return 64^N Q, 64^N and the largest b >= 0 with Q < 4^(-b), if any."""
    if not 0 <= k <= n or t < 0:
        raise ValueError("need 0 <= k <= N and time >= 0")
    values = survivors(k, t)
    if k < n:
        values.extend(counts(n - 1)[k:])
    units = 2 * 31**n + sum(v << (6 * n - 2 * j) for j, v in enumerate(values))
    denominator = 1 << (6 * n)
    limit = (denominator - 1) // units
    b = (limit.bit_length() - 1) // 2 if limit else None
    return Certificate(units, denominator, b)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, help="number of directly tested blocks")
    parser.add_argument("N", type=int, help="first block using the geometric bound")
    parser.add_argument("t", type=int, help="shortcut steps in the direct test")
    args = parser.parse_args()
    try:
        result = evaluate(args.k, args.N, args.t)
    except ValueError as exc:
        parser.error(str(exc))
    print("k N t units denominator b last")
    print(args.k, args.N, args.t, *result, result.last())


if __name__ == "__main__":
    main()

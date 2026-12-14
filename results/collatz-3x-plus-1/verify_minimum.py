"""Least restored images, with a global certificate from a finite cutoff."""

from __future__ import annotations

from argparse import ArgumentParser
from typing import NamedTuple

from verify_linear_scan import grow


class Minimum(NamedTuple):
    image: int
    start: int

    @property
    def time(self) -> int:
        return (self.image & -self.image).bit_length() - 1

    @property
    def target(self) -> int:
        return self.image >> self.time


def minima(limit: int, depth: int, batch: int = 1 << 16) -> list[Minimum]:
    """Return the certified prefix through at most depth, starting at zero.

    At depth d keep only images below 3**d * limit. Any discarded path
    stays above the cutoff. A missing row therefore ends the prefix.
    The other rows are global minima since F**d(x) >= 3**d * x.
    """
    if limit < 1 or depth < 0 or batch < 1:
        raise ValueError("require a positive cutoff and batch, and depth >= 0")
    rows = []
    for first in range(1, limit, 2 * batch):
        # F commutes with doubling. No even start can minimize.
        paths = {x: x for x in range(first, min(first + 2 * batch, limit), 2)}
        cutoff = limit
        for d in range(depth + 1):
            if not paths:
                break
            z = min(paths)
            candidate = Minimum(z, paths[z])
            if d == len(rows):
                rows.append(candidate)
            elif candidate < rows[d]:
                rows[d] = candidate
            if d == depth:
                break
            cutoff *= 3
            # Equal images have equal futures. Insertion order keeps
            # the least start first, including after earlier mergers.
            children = {}
            for z, x in paths.items():
                w = grow(z)
                if w < cutoff:
                    children.setdefault(w, x)
            paths = children
    return rows


def jumps(rows: list[Minimum]) -> list[int]:
    """Indices d with m_(d+1) < F(m_d), independent of source ties."""
    return [
        d
        for d, (u, v) in enumerate(zip(rows, rows[1:]))
        if v.image < grow(u.image)
    ]


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, help="cutoff exponent, limit = 2**k")
    parser.add_argument("depth", type=int, help="last requested odd depth")
    parser.add_argument("--all", action="store_true", help="show every certified row")
    args = parser.parse_args()
    if min(args.k, args.depth) < 0:
        parser.error("require k >= 0 and depth >= 0")
    rows = minima(1 << args.k, args.depth)
    changes = jumps(rows)
    print(f"certified rows: {len(rows)}, strict changes: {len(changes)}")
    print("d start time target")
    for d, v in enumerate(rows):
        if args.all or d in changes or d - 1 in changes:
            print(d, v.start, v.time, v.target)


if __name__ == "__main__":
    main()

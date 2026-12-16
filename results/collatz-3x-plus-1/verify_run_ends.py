"""Exact shortcut comparisons after a run of trailing binary ones."""

from __future__ import annotations


def tail(z: int, length: int) -> tuple[int, int]:
    """Return d,c where 2^length (T^length(z-1)+1) = 3^d z+c."""
    d = c = 0
    for i in range(length):
        if z % 2:
            z = (z+1)//2
            c += 1 << i
        else:
            z = 3*z//2
            d += 1
            c *= 3
    return d, c


def classes(length: int) -> list[set[int]]:
    """Index h contains the odd W residues matching the start (x+1)/2^h-1."""
    size = 1 << length
    rows = [tail(w, length) for w in range(1, size, 2)]
    matches = [set() for _ in range(length+1)]
    for z, (extra, offset) in zip(range(1, size, 2), rows):
        w = z
        for h in range(1, extra+1):
            w = 3*w % size
            d, c = rows[w//2]
            if extra == d+h and c == offset:
                matches[h].add(w)
    return matches


def main() -> None:
    length = 19
    data = classes(length)
    covered = set()
    print("precision", length, "odd residues", 1 << (length-1))
    for h, group in enumerate(data[1:], 1):
        if not group:
            continue
        new = group-covered
        print("h", h, "matches", len(group), "additional", len(new),
              "total", len(covered | group))
        covered.update(group)
    print("allowed by this test", (1 << (length-1))-len(covered))


if __name__ == "__main__":
    main()

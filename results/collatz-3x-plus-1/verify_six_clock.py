"""The earliest simultaneous equality of (odd count, position) among six starts.

No trajectory or search is needed. The elapsed ordinary time refers to
the meeting, not to the subsequent first visit to one. See six-neighbours.md.
"""

from __future__ import annotations

from argparse import ArgumentParser
from typing import NamedTuple


class Meeting(NamedTuple):
    left: int
    right: int
    shortcuts: int
    odd: int
    value: int

    @property
    def ordinary(self) -> int:
        return self.shortcuts + self.odd


def _valuation(w: int) -> int:
    return (w & -w).bit_length() - 1


def date(x: int) -> int:
    """The date alone requires just low bits and the length of one run."""
    if x < 8:
        raise ValueError("the six-start theorem requires x >= 8")
    if x % 8 <= 4:
        return 3
    if x % 16 == 13:
        return _valuation(x + 3) + 2
    return 4


def meeting(x: int) -> Meeting:
    """A pair at the earliest date with its two counts and common value."""
    t = date(x)
    if t == 3:
        k = x // 8
        return Meeting(8*k+4, 8*k+5, 3, 1, 3*k+2)
    if t == 4:
        z = (x+7) // 8
        if z % 2:
            return Meeting(8*z, 8*z+2, 4, 1, (3*z+1)//2)
        return Meeting(8*z+2, 8*z+3, 4, 2, (9*z+4)//2)
    n = t - 2
    c = (x+3) >> n
    z = (3**(n-2)*c-1) // 2
    if z % 2:
        return Meeting(x, x+1, t, n-1, (3*z+1)//2)
    return Meeting(x+1, x+2, t, n, (9*z+4)//2)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("--date-only", action="store_true",
                        help="give just the first date, without forming any power of three")
    args = parser.parse_args()
    if args.x < 8:
        parser.error("require x >= 8")
    if args.date_only:
        print(date(args.x))
        return
    m = meeting(args.x)
    print(f"starts={m.left},{m.right} value={m.value}")
    print(f"meeting: shortcuts={m.shortcuts}, odd={m.odd}, ordinary={m.ordinary}")


if __name__ == "__main__":
    main()

"""Generate individual members of the common-prefix family in odd-budget.md.

An index selects one start out of 2**a without constructing a tree.
A finite tail budget is in ordinary steps from the small endpoint.
"""

from __future__ import annotations

from argparse import ArgumentParser
from typing import NamedTuple

from verify_delay import Clock
from verify_marked_jump import block, deadline


class Member(NamedTuple):
    start: int
    prefix: int
    omitted: int
    endpoint: int
    path: Clock


def predecessor(y: int, branch: int) -> tuple[int, int]:
    """Reverse one odd shortcut and e-1 halvings, keeping a unit modulo 3."""
    if y <= 0 or y % 3 == 0 or branch not in (0, 1):
        raise ValueError("need a positive unit modulo 3 and a binary branch")
    residue = 4 + 3*branch
    e = next(i for i in range(1, 7) if (y << i) % 9 == residue)
    return ((y << e)-1)//3, e


def lift_odd(x: int, size: int) -> int:
    """Prepend two odd inputs in exactly size shortcuts, starting odd."""
    if x <= 0 or x % 3 == 0 or size < 8:
        raise ValueError("need a positive unit modulo 3 and size >= 8")
    for e in range(2, 8):
        if (x << e) % 9 in (4, 7):
            y = ((x << e)-1)//3
            if (y << (size-e)) % 3 == 1:
                return ((y << (size-e))-1)//3
    raise ArithmeticError("missing two-step lift")


def member(length: int, copies: int, a: int, *, width: int | None = None,
           v: int | None = None, index: int = 0, odd_padding: int = 0) -> Member:
    """Construct (7)-(8). Use the same width, v and odd_padding in every row."""
    if length < 3 or copies <= 0 or a <= 0:
        raise ValueError("require L >= 3 and positive j,a")
    q = (1 << length)-3
    time = length*copies
    if width is None:
        width = 6*a
    if width < 6*a or index < 0 or index.bit_length() > a:
        raise ValueError("need width >= 6a and 0 <= index < 2**a")
    if odd_padding and odd_padding < 8:
        raise ValueError("odd padding must be zero or >= 8")
    if pow(3, a, q) != 1:
        raise ValueError("3**a must equal 1 modulo 2**L-3")
    if v is None:
        v = 2*q-pow(2, -time, q)
    if v < q or (pow(2, time, q)*v+1) % q:
        raise ValueError("require v >= Q and 1+2**(L*j)*v divisible by Q")
    prefix = (v << time)//q
    x = ((v*3**a << time)+1)//q
    left = width
    for i in range(a):
        x, e = predecessor(x, (index >> i) & 1)
        left -= e
    x <<= left
    endpoint = (1+v*3**(a+copies))//q
    if odd_padding:
        x = lift_odd(x, odd_padding)
        prefix //= 9
    omitted = width+odd_padding
    path = Clock(omitted+time, a+copies+(2 if odd_padding else 0))
    if not (prefix << omitted) < x < ((prefix+1) << omitted):
        raise ArithmeticError("wrong prefix")
    return Member(x, prefix, omitted, endpoint, path)


def verify(row: Member, tail_budget: int) -> Clock | None:
    """Independently check the prescribed path and search the remaining tail."""
    if tail_budget < 0:
        raise ValueError("negative tail budget")
    part = block(row.start, row.path.t)
    if (part.value, part.odd) != (row.endpoint, row.path.d) or row.endpoint <= 2:
        raise ArithmeticError("wrong path or possible prior hit")
    # Once an input reaches 1, subsequent shortcuts stay in {1,2}.
    tail = deadline(row.endpoint, tail_budget)
    if tail is None:
        return None
    return Clock(row.path.t+tail.t, row.path.d+tail.d)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("length", type=int, metavar="L")
    parser.add_argument("copies", type=int, metavar="j")
    parser.add_argument("counts", type=int, nargs="+", metavar="a")
    parser.add_argument("--v", type=int)
    parser.add_argument("--index", type=int, default=0)
    parser.add_argument("--odd-padding", type=int, default=0, metavar="S")
    parser.add_argument("--tail", type=int, default=1024, metavar="D")
    args = parser.parse_args()
    width = 6*max(args.counts)
    try:
        for i, a in enumerate(args.counts):
            row = member(args.length, args.copies, a, width=width, v=args.v,
                         index=args.index, odd_padding=args.odd_padding)
            clock = verify(row, args.tail)
            if not i:
                print(f"length={row.start.bit_length()}, prefix={row.prefix:#x}, "
                      f"common bits={row.prefix.bit_length()}, omitted={row.omitted}")
            print(f"a={a}, x={row.start:#x}, endpoint={row.endpoint}")
            if clock is None:
                print(f"  no first hit within {args.tail} ordinary steps from endpoint")
            else:
                print(f"  shortcuts={clock.t}, odd={clock.d}, ordinary={clock.time}")
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()

"""Recover Collatz clocks and the first mismatch from binary positions."""

from __future__ import annotations

from argparse import ArgumentParser
from collections import deque
from itertools import islice
from typing import Iterable, Iterator

from verify_delay import Clock, check
from verify_joint import ternary
from verify_linear_scan import grow
from verify_mismatch import Jump, Schedule, schedule
from verify_residue import prefix


def readings(x: int) -> Iterator[int]:
    """B_0, B_1, ... with the first two readings defined by exact division."""
    check(x, 0)
    yield (16*x//9).bit_length()-1
    yield (16*x//3).bit_length()-1
    while True:
        yield x.bit_length()+3
        x = grow(x)


def decode(stream: Iterable[int]) -> Clock | None:
    """Use a finite prefix of the readings, without access to the source."""
    window = deque(maxlen=4)
    for j, value in enumerate(stream):
        window.append(value)
        if j >= 3 and value == window[0]+6:
            return Clock(window[0], j-3)
    return None


def clock(x: int, depth: int) -> Clock | None:
    """Test all odd depths through depth, using readings through depth+3."""
    check(x, depth)
    return decode(islice(readings(x), depth+4))


def jump(x: int, budget: int, plan: Schedule | None = None) -> Jump | None:
    """Return the first mismatch within the given shortcut budget."""
    check(x, budget)
    plan = schedule(x) if plan is None else plan
    w = plan.shift(x)
    p, u = plan.pairs[-1]
    k = ternary(x) + w*u//p + 1
    image = x
    a = 0
    while image.bit_length()-1 <= budget:
        t = image.bit_length()-1
        prediction = ((k+a)*p-1)//u
        if prediction < w+t:
            if prediction+1 != w+t or w+t > p:
                raise AssertionError("invalid prediction")
            remainder = image - (1 << t)
            low, h = prefix(remainder, t) if remainder else (0, 0)
            return Jump(p, w, t-1, plan.pick(w+t), 3**h+low, a+h)
        if prediction != w+t:
            raise AssertionError("positions disagree before the crossing")
        a += 1
        image = grow(image)
    return None


def seed(d: int, b: int) -> int:
    """d odd steps followed by b halvings."""
    if d < 0 or b < 2:
        raise ValueError("require d >= 0 and b >= 2")
    m, r = divmod((1 << b)+1, 3**d)
    if r:
        raise ValueError("3**d must divide 2**b+1")
    return (m << d)-1


def offset(d: int, i: int) -> int:
    """The positive remainder of the i-th right neighbour for large b."""
    check(i, d)
    scale = 3**d
    c = (1 << d) + scale*(i-1)
    for _ in range(d):
        c = 3*c + scale*(c & -c)
    z, r = divmod(c, scale)
    if r:
        raise ArithmeticError("invalid remainder")
    return z


def bound(d: int, n: int, m: int) -> int:
    if min(d, n, m) < 0:
        raise ValueError("nonnegative depth, delay and width required")
    scale = 3**d
    return (9*scale+1)*(3+scale)**(d+n)*scale*(m+1)


def family(d: int, b: int, width: int, depth: int) -> None:
    x = seed(d, b)
    budget = bound(d, 0, width)
    if budget >= 1 << (d+b):
        raise ValueError("choose a larger admissible b for the uniform bound")
    print("bound", budget, "threshold", 1 << (d+b))
    for i in range(width+1):
        data = list(islice(readings(x+i), d+4))
        result = clock(x+i, depth)
        print(x+i, data, offset(d, i) if i else 0, result if result else "pending")


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("starts", type=int, nargs="*")
    parser.add_argument("--depth", type=int, default=512, help="maximum odd depth to test")
    parser.add_argument("--budget", type=int, default=1000, help="shortcut budget for a mismatch")
    parser.add_argument("--family", type=int, nargs=3, metavar=("D", "B", "WIDTH"))
    args = parser.parse_args()
    if not args.starts and args.family is None:
        parser.error("supply a start or --family")
    try:
        check(1, args.depth)
        check(1, args.budget)
        if args.family is not None:
            family(*args.family, args.depth)
        for x in args.starts:
            c = clock(x, args.depth)
            row = jump(x, args.budget)
            print(x, c if c else "pending", row if row else "pending")
    except ValueError as err:
        parser.error(str(err))


if __name__ == "__main__":
    main()

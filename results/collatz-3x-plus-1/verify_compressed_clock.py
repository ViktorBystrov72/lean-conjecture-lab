"""Exact first visits from compressed binary strings and odd divisors.

Arguments are binary strings, optionally followed by ^ and a decimal
repeat count. Concatenate them from the left to get A. The actual input
is floor(A / divisor). The odd budget is tested, never assumed.
See compressed-clock.md.
"""

from __future__ import annotations

from argparse import ArgumentParser
from typing import NamedTuple

from verify_delay import Clock
from verify_marked_jump import deadline


class Node(NamedTuple):
    length: int
    high: int
    low: int


class Grammar:
    """Binary straight-line program. Nodes 0 and 1 are the two terminals."""

    def __init__(self) -> None:
        self.nodes = [Node(1, -1, -1), Node(1, -1, -1)]

    def _check(self, i: int) -> None:
        if not 0 <= i < len(self.nodes):
            raise ValueError("invalid node")

    def join(self, high: int, low: int) -> int:
        self._check(high)
        self._check(low)
        size = self.nodes[high].length + self.nodes[low].length
        self.nodes.append(Node(size, high, low))
        return len(self.nodes)-1

    def concat(self, roots: list[int]) -> int:
        if not roots:
            raise ValueError("empty input")
        for i in roots:
            self._check(i)
        while len(roots) > 1:
            layer = [self.join(a, b) for a, b in zip(roots[::2], roots[1::2])]
            if len(roots) % 2:
                layer.append(roots[-1])
            roots = layer
        return roots[0]

    def repeat(self, root: int, count: int) -> int:
        self._check(root)
        if count <= 0:
            raise ValueError("repeat count must be positive")
        parts = []
        while count:
            if count & 1:
                parts.append(root)
            count >>= 1
            if count:
                root = self.join(root, root)
        return self.concat(parts)

    def literal(self, bits: str) -> int:
        if not bits or set(bits) - {"0", "1"}:
            raise ValueError("expected nonempty binary digits")
        return self.concat([int(bit) for bit in bits])

    def word(self, terms: list[str]) -> int:
        roots = []
        for term in terms:
            bits, sep, copies = term.partition("^")
            root = self.literal(bits)
            if sep:
                if not copies.isascii() or not copies.isdecimal():
                    raise ValueError("expected a positive decimal repeat count")
                root = self.repeat(root, int(copies))
            roots.append(root)
        return self.concat(roots)

    def residue(self, root: int, modulus: int) -> int:
        self._check(root)
        if modulus < 1:
            raise ValueError("nonpositive modulus")
        power = [2 % modulus, 2 % modulus]
        value = [0, 1 % modulus]
        for _, a, b in self.nodes[2:root+1]:
            power.append(power[a]*power[b] % modulus)
            value.append((value[a]*power[b]+value[b]) % modulus)
        return value[root]

    def leading(self, root: int, count: int) -> int:
        """Read only count top digits. Callers use at most bitlength(divisor)+1."""
        self._check(root)
        if not 0 <= count <= self.nodes[root].length:
            raise ValueError("invalid prefix size")
        stack = [root]
        value = 0
        while count:
            i = stack.pop()
            if i < 2:
                value = 2*value+i
                count -= 1
            else:
                node = self.nodes[i]
                stack.extend((node.low, node.high))
        return value


class Link(NamedTuple):
    enter: int
    leave: int


# A short node stores its literal value. A long node has at most one link.
Summary = int | Link | None


class Cut(NamedTuple):
    length: int
    value: int
    odd_positions: tuple[int, ...]

    @property
    def odd(self) -> int:
        return len(self.odd_positions)


class Overflow(NamedTuple):
    length: int
    first_excess: int   # zero-based shortcut input index
    budget: int


class BlockTable:
    """Partial maps for blocks containing only even shortcut inputs."""

    def __init__(self, grammar: Grammar, root: int, divisor: int, budget: int):
        grammar._check(root)
        if divisor <= 0 or not divisor % 2 or budget < 0:
            raise ValueError("need a positive odd divisor and a nonnegative budget")
        self.grammar = grammar
        self.root = root
        self.budget = budget
        self.divisor = divisor
        self.c = 3**budget
        self.shift = divisor*self.c
        self.bound = 3*self.shift
        self.width = (self.bound-1).bit_length()
        self.table: list[Summary] = [0, 1]
        for node in grammar.nodes[2:root+1]:
            self.table.append(self._join(node))

    def _apply(self, i: int, carry: int) -> int | None:
        item = self.table[i]
        if item is None:
            return None
        if isinstance(item, Link):
            return item.leave if item.enter == carry else None
        power = 1 << self.grammar.nodes[i].length
        result, remainder = divmod(carry-self.shift+self.c*item, power)
        return None if remainder else result+self.shift

    def _join(self, node: Node) -> Summary:
        size, high, low = node
        lo, hi = self.table[low], self.table[high]
        if lo is None or hi is None:
            return None
        if isinstance(lo, Link):
            out = self._apply(high, lo.leave)
            return None if out is None else Link(lo.enter, out)
        m = self.grammar.nodes[low].length
        if isinstance(hi, Link):
            start = self.shift + ((hi.enter-self.shift) << m) - self.c*lo
            return Link(start, hi.leave) if 0 <= start < self.bound else None
        # Only two short children reach here, even if the word is enormous.
        value = (hi << m) + lo
        if size < self.width:
            return value
        delta = self.c*value-self.shift
        start = -delta % (1 << size)
        if start >= self.bound:
            return None
        return Link(start, self.shift + ((delta+start) >> size))

    def cut(self) -> Cut | Overflow:
        """At n-1 shortcuts return the exact pair or the (M+1)st odd position."""
        g, root, b = self.grammar, self.root, self.divisor
        size, width = g.nodes[root].length, b.bit_length()
        if size < width or g.leading(root, 1) != 1:
            raise ValueError("need a normalized numerator at least the divisor")
        h = size-width-int(g.leading(root, width) < b)
        if h < 0:
            raise ValueError("the quotient must be positive")
        top = g.leading(root, size-h)
        carry = self.c*(b-g.residue(root, b))
        bonus = self.shift
        done = 0
        positions = []
        stack = [root]
        while done < h:
            i = stack.pop()
            node = g.nodes[i]
            if node.length <= h-done:
                after = self._apply(i, carry)
                if after is not None:
                    carry = after
                    done += node.length
                    continue
            if i >= 2:
                # Low part first. At most one branch straddles the cut at each depth.
                stack.extend((node.high, node.low))
                continue
            if len(positions) == self.budget:
                return Overflow(h+1, done, self.budget)
            positions.append(done)
            bonus //= 3
            carry = (carry+self.shift+self.c*i+bonus)//2
            done += 1

        value, error = divmod(carry-self.shift+self.c*top, bonus)
        if error or not 0 < value < 3*self.c:
            raise ArithmeticError("inconsistent cut invariant")
        return Cut(h+1, value, tuple(positions))


def first(cut: Cut | Overflow, budget: int) -> Clock | None:
    """Decide the arrival question at the table's budget, or a smaller one."""
    if budget < 0:
        raise ValueError("negative odd budget")
    if isinstance(cut, Overflow) and budget > cut.budget:
        raise ValueError("recompute the cut at the larger budget")
    if isinstance(cut, Overflow) or cut.odd > budget:
        return None
    tail = deadline(cut.value, 3*budget+1-cut.odd)
    if tail is None or cut.odd+tail.d > budget:
        return None
    return Clock(cut.length-1+tail.t, cut.odd+tail.d)


def bounded(grammar: Grammar, root: int, divisor: int, budget: int) -> Clock | None:
    return first(BlockTable(grammar, root, divisor, budget).cut(), budget)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("terms", nargs="+", metavar="BITS[^COUNT]")
    parser.add_argument("--divisor", type=int, default=1, help="positive odd integer")
    parser.add_argument("--budget", type=int, required=True, help="test up to M odd inputs")
    parser.add_argument("--state", action="store_true", help="only compute the cut at n-1")
    args = parser.parse_args()
    g = Grammar()
    try:
        root = g.word(args.terms)
        cut = BlockTable(g, root, args.divisor, args.budget).cut()
    except ValueError as error:
        parser.error(str(error))
    print(f"length={cut.length}, grammar nodes={len(g.nodes)}")
    if isinstance(cut, Overflow):
        print(f"odd budget exceeded at shortcut input {cut.first_excess}")
    else:
        print(f"at shortcut {cut.length-1}: value={cut.value}, odd={cut.odd}")
    if args.state:
        return
    clock = first(cut, args.budget)
    if clock is None:
        print(f"no first visit with at most {args.budget} odd steps")
    else:
        print(f"first visit: shortcuts={clock.t}, odd={clock.d}, ordinary={clock.time}")


if __name__ == "__main__":
    main()

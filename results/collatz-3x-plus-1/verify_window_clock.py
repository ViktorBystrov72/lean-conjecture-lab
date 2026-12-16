"""Optimal center changes with a variable shortcut jump bound.

A trial examines one block of at most L shortcuts. Every decrease of the
running upper endpoint preserves all earlier window constraints of the
current piece. Only an upward miss is a certified cut. See quarter-grid.md.
"""

from __future__ import annotations

from argparse import ArgumentParser
from fractions import Fraction
from typing import NamedTuple

from verify_delay import Clock, check
from verify_marked_jump import block, first_in_block
from verify_quarter_grid import State


class Point(NamedTuple):
    node: State
    unit: int  # h_i multiplied by the common frame scale


class Phase(NamedTuple):
    start: int  # first constrained window (start, start+L]
    center: Fraction
    witness: int  # window whose upper endpoint is center


class Plan(NamedTuple):
    clock: Clock | None
    phases: tuple[Phase, ...]
    trials: tuple[int, ...]  # sources of local blocks in the search

    @property
    def conflicts(self) -> tuple[tuple[int, int], ...]:
        return tuple((p.witness, q.start) for p, q in zip(self.phases, self.phases[1:]))


class Frame(NamedTuple):
    scale: int
    points: list[Point]

    def limits(self, radius: int) -> tuple[list[int], list[int]]:
        lo = [(4*p.node.y+1-radius)*p.unit for p in self.points]
        hi = [(4*p.node.y+1+radius)*p.unit for p in self.points]
        return lo, hi

    def last(self, lo: list[int], hi: list[int], center: Fraction) -> State:
        """Rightmost admissible landing, using cross multiplication."""
        c, d = center.numerator*self.scale, center.denominator
        for p, l, h in zip(reversed(self.points), reversed(lo), reversed(hi)):
            if l*d <= c <= h*d:
                return p.node
        raise ValueError("center misses a required window")


def frame(state: State, horizon: int, jump: int) -> Frame | Clock | None:
    """One marked jump. The two exits are a hit and exhausting the horizon."""
    i, a, y = state
    size = min(jump, horizon-i)
    summary = block(y, size, record=True)
    visit = first_in_block(y, size, summary)
    if visit is not None:
        return Clock(i+visit.t, a+visit.d)
    if i+size == horizon:
        return None
    # Work in a common integer scale. All local values come from (1)
    # on the transcript, with no further evaluations of the shortcut.
    scale = 3**(a+summary.odd)
    unit = (1 << i)*3**summary.odd
    u = (4*y+1)*unit
    points = []
    for j in range(1, size+1):
        bit = (summary.bits >> (j-1)) & 1
        u += unit
        unit *= 2
        if bit:
            unit //= 3
            a += 1
        points.append(Point(State(i+j, a, (u//unit-1)//4), unit))
    return Frame(scale, points)


def solve(x: int, horizon: int, jump: int, radius: int) -> Plan:
    """The plan uses the fewest cuts over all choices of jumps and centers."""
    check(x, horizon)
    if jump < 1 or radius < 1:
        raise ValueError("positive jump and integer radius required")
    state = State(0, 0, x)
    phases: list[Phase] = []
    trials = []
    while True:
        trials.append(state.i)
        view = frame(state, horizon, jump)
        if not isinstance(view, Frame):
            return Plan(view, tuple(phases), tuple(trials))
        lo, hi = view.limits(radius)
        top = Fraction(max(hi), view.scale)
        if not phases or phases[-1].center*view.scale < min(lo):
            phases.append(Phase(state.i, top, state.i))
        elif top < phases[-1].center:
            phases[-1] = Phase(phases[-1].start, top, state.i)
        state = view.last(lo, hi, phases[-1].center)


def realize(x: int, horizon: int, jump: int, radius: int, plan: Plan) -> tuple[int, ...]:
    """Instantiate the final centers, which can differ from trial centers."""
    check(x, horizon)
    if min(jump, radius) < 1:
        raise ValueError("positive jump and integer radius required")
    state = State(0, 0, x)
    dates = [0]
    phase = -1
    while True:
        view = frame(state, horizon, jump)
        if not isinstance(view, Frame):
            if view != plan.clock or phase+1 != len(plan.phases):
                raise ValueError("incorrect terminal or phase count")
            end = horizon if view is None else view.t
            if end > dates[-1]:
                dates.append(end)
            return tuple(dates)
        if phase+1 < len(plan.phases) and plan.phases[phase+1].start == state.i:
            phase += 1
        if phase < 0:
            raise ValueError("no initial center")
        lo, hi = view.limits(radius)
        state = view.last(lo, hi, plan.phases[phase].center)
        dates.append(state.i)


def least_radius(x: int, horizon: int, jump: int) -> tuple[int, Plan]:
    """Least positive integer radius allowing a single center."""
    high = 1
    plan = solve(x, horizon, jump, high)
    while plan.conflicts:
        high *= 2
        plan = solve(x, horizon, jump, high)
    low = high//2
    while high-low > 1:
        mid = (low+high)//2
        trial = solve(x, horizon, jump, mid)
        if trial.conflicts:
            low = mid
        else:
            high, plan = mid, trial
    return high, plan


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("--horizon", type=int, required=True)
    parser.add_argument("--jump", type=int, required=True)
    parser.add_argument("--radius", type=int, help="otherwise minimize over positive integers")
    args = parser.parse_args()
    if (args.x < 1 or args.jump < 1 or args.horizon < 0 or
            (args.radius is not None and args.radius < 1)):
        parser.error("positive x, jump, radius and nonnegative horizon required")
    if args.radius is None:
        radius, plan = least_radius(args.x, args.horizon, args.jump)
    else:
        radius = args.radius
        plan = solve(args.x, args.horizon, args.jump, radius)
    dates = realize(args.x, args.horizon, args.jump, radius, plan)
    c = plan.clock
    if c is None:
        print(f"no first visit through shortcut {args.horizon}")
    else:
        print(f"first visit: shortcuts={c.t}, odd={c.d}, ordinary={c.time}")
    print(f"radius={radius}, cuts={list(plan.conflicts)}")
    print(f"trial blocks at this radius={len(plan.trials)}, final dates={list(dates)}")


if __name__ == "__main__":
    main()

"""Exact motion of the scaled closed cubes in a remote-grid witness.

The moving material is the union of (i + [0,1]^3) / (n+4) for i in the
witness. Each segment takes local time in [0,1]. At rational times pose()
returns an integer quaternion and an exact rational translation. The sign
and nonzero common scale of the quaternion have no geometric effect.
"""

from fractions import Fraction
from typing import NamedTuple

from remote_grid import rotate, rotation_legs, small_witness


class Segment(NamedTuple):
    kind: str
    start: tuple
    end: tuple


class Pose(NamedTuple):
    quaternion: tuple
    translation: tuple


class Passage:
    """Decode a graph walk, with both directions of label change allowed."""

    def __init__(self, n, points, walk, length=6):
        self.length = Fraction(length)
        if self.length < 6:
            raise ValueError("this decoder requires clear length at least six")
        self.n = n
        self.points = frozenset(points)
        legs = rotation_legs(n, self.points, walk)
        first = legs[0][1]
        last = legs[-1][2]
        self.segments = [Segment("entry", first, first)]
        old = 0
        for label, a, b in legs:
            if label != old:
                self.segments.append(Segment("up" if label else "down", a, a))
            self.segments.append(Segment("upper" if label else "lower", a, b))
            old = label
        self.segments.append(Segment("exit", last, last))

    def supports(self, q):
        """Extrema over all closed cubes, including the free unit offsets."""
        sites = tuple(rotate(q, p) for p in self.points)
        edges = [rotate(q, p) for p in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
        den = (self.n + 4) * sum(c*c for c in q)
        bounds = []
        for axis in range(3):
            lo = min(p[axis] for p in sites) + sum(min(0, u[axis]) for u in edges)
            hi = max(p[axis] for p in sites) + sum(max(0, u[axis]) for u in edges)
            bounds.append((Fraction(lo, den), Fraction(hi, den)))
        return bounds

    def pose(self, index, time):
        """Return the rotation and translation, including the axial slides."""
        t = Fraction(time)
        if not 0 <= t <= 1:
            raise ValueError("time must be in [0,1]")
        kind, a, b = self.segments[index]
        q = tuple((t.denominator - t.numerator)*x + t.numerator*y
                  for x, y in zip(a, b))
        (_, xmax), (ymin, ymax), (zmin, _) = self.supports(q)
        x, z = 1 - xmax, -zmin
        low, high = -ymin, self.length + 2 - ymax
        if kind == "entry":
            x += t - 1
        if kind == "exit":
            z += t
        if kind == "up":
            y = low + t * (high - low)
        elif kind == "down":
            y = high + t * (low - high)
        elif kind in ("lower", "entry"):
            y = low
        else:
            y = high
        return Pose(q, (x, y, z))

    def volume(self):
        return Fraction(len(self.points), (self.n + 4)**3)


if __name__ == "__main__":
    for level in (1, 2, 3, 4):
        passage = Passage(level, *small_witness(level))
        print(f"n = {level}, volume {passage.volume()}, {len(passage.segments)} segments")
        print("entry", passage.pose(0, 0))
        print("exit", passage.pose(-1, 1))

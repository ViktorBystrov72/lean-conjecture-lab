"""Independent rational check of the low-inclination bridge bounds."""

import argparse
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, isqrt, prod


@dataclass(frozen=True)
class Interval:
    lo: F
    hi: F

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        ends = [a * b for a, b in product((self.lo, self.hi), (other.lo, other.hi))]
        return Interval(min(ends), max(ends))

    def __truediv__(self, other):
        if other.lo <= 0:
            raise ValueError("division requires a positive interval")
        return self * Interval(1 / other.hi, 1 / other.lo)


ONE = Interval(F(1), F(1))
FOUR = Interval(F(4), F(4))


def root_bounds(value):
    digits = 10**9
    root = isqrt(value.numerator * digits**2 // value.denominator)
    return Interval(F(root, digits), F(root + 1, digits))


def angle(slope):
    """Bound sine and cosine over the ordinary tangent parameter."""
    left = root_bounds(1 + slope.lo**2)
    right = root_bounds(1 + slope.hi**2)
    return (Interval(1 / right.hi, 1 / left.lo),
            Interval(slope.lo / left.hi, slope.hi / right.lo))


def positive(value):
    return max(F(0), value)


def uniform_polynomial(widths, height, degree):
    """Alternating simplex volumes for a sum of centered uniforms."""
    intercept = height + sum(widths) / 2
    result = F(0)
    for count in range(len(widths) + 1):
        for chosen in combinations(widths, count):
            result += (-1)**count * positive(intercept - sum(chosen))**degree
    return result / (factorial(degree) * prod(widths))


def wing_requirement(a, b, rate, u, v):
    coefficient = max(F(0), -a.lo / u.lo, -b.lo / v.lo)
    deficit = positive(4 * rate.lo - 1 - positive(a.hi) - positive(b.hi))
    if deficit and not coefficient:
        return None
    return coefficient, (deficit / coefficient if deficit else F(0))


def wing_volume(a, b, rate, offset):
    # An independent expression for (3) as a three-uniform CDF.
    widths = tuple(w for w in (abs(a), abs(b), rate) if w)
    return uniform_polynomial(widths, offset + (a + b - rate) / 2, len(widths))


def cap_sum(radius, deficit):
    low, high = (positive(radius - F(1, 2) + s * deficit / 2) for s in (-1, 1))
    return low**2 * (3 * radius - low) + high**2 * (3 * radius - high)


def outside_budget(radius, weights, budget):
    """Maximize the convex sum by enumerating all possible vertices."""
    count = len(weights)
    baseline, full = cap_sum(radius, F(0)), cap_sum(radius, F(1))
    best = count * baseline
    for flags in product((False, True), repeat=count):
        free = budget - sum(w for w, used in zip(weights, flags) if used)
        if free < 0:
            continue
        total = count * baseline + sum(flags) * (full - baseline)
        best = max(best, total)
        if free:
            for weight, used in zip(weights, flags):
                if not used:
                    fraction = min(F(1), free / weight)
                    best = max(best, total - baseline + cap_sum(radius, fraction))
    return best


def midpoint_geometry(k, eta, u, v):
    horizontal = positive(((FOUR * eta - u - v) / k).lo)
    diameter = max(F(4), root_bounds(16 + horizontal**2).lo)
    axial, transverse = 17 * diameter / 40 - 1, 3 * diameter / 8 - 1
    radius = root_bounds(transverse**2 + (axial**2 - transverse**2) / diameter**2).hi
    return radius, F(157, 150) * axial * transverse**2 / radius**3


def midpoint_cap(k, eta, nx, nz, u, v, allowance, core, wings, need, threshold):
    radius, factor = midpoint_geometry(k, eta, u, v)
    world, body = ((k * nx).lo, (k * nz).lo), (u.lo, v.lo)
    sphere = 4 * radius**3
    full_outside = outside_budget(radius, world + body, allowance)
    remaining = positive(core - factor * positive(sphere - full_outside))
    x, z = wings
    need_x, need_z = need
    coarse = remaining + (x(allowance - need_z) + z(allowance - need_x)) / k.lo
    if coarse < threshold:
        return coarse

    material_step = (allowance - need_x - need_z) / 13
    cap = F(0)
    for j in range(13):
        lower = need_x + need_z + material_step * j
        upper = lower + material_step
        outside = outside_budget(radius, body, upper) + outside_budget(radius, world, allowance - lower)
        core_cap = min(remaining, positive(core - factor * positive(sphere - outside)))
        free = upper - need_x - need_z
        coarse_wings = x(upper - need_z) + z(upper - need_x)
        if core_cap + coarse_wings / k.lo < threshold:
            cap = max(cap, core_cap + coarse_wings / k.lo)
            continue
        pieces = 13
        step = free / pieces
        wing_cap = max(x(need_x + (i + 1) * step) + z(upper - need_x - i * step)
                       for i in range(pieces))
        cap = max(cap, core_cap + wing_cap / k.lo)
    return min(coarse, cap)


def volume_cap(k, direction, material, sign, contraction, midpoint_target=None):
    eta = Interval(root_bounds(1 - k.hi**2).lo, root_bounds(1 - k.lo**2).hi)
    nx, nz = angle(direction)
    u, v = angle(material)
    allowance = (u + v + k * (nx + nz) - FOUR * eta).hi
    if allowance < 0:
        return F(0)
    ju, jv = (-v, u) if sign > 0 else (v, -u)
    x_rate, z_rate = eta * nx / k, eta * nz / k
    ax, bx = nx / k * u - nz * ju, nx / k * v - nz * jv
    az, bz = nz / k * u + nx * ju, nz / k * v + nx * jv
    x, z = wing_requirement(ax, bx, x_rate, u, v), wing_requirement(az, bz, z_rate, u, v)
    if x is None or z is None or x[1] + z[1] > allowance:
        return F(0)
    x_bound = wing_volume(ax.hi, bx.hi, x_rate.lo,
                          1 - 4 * x_rate.lo + x[0] * (allowance - z[1]))
    z_bound = wing_volume(az.hi, bz.hi, z_rate.lo,
                          1 - 4 * z_rate.lo + z[0] * (allowance - x[1]))
    core = uniform_polynomial(tuple(eta.lo * i.lo for i in (nx, nz, u, v)), F(0), 3)
    if midpoint_target is not None:
        def x_given(e):
            return wing_volume(ax.hi, bx.hi, x_rate.lo, 1 - 4*x_rate.lo + x[0]*e)

        def z_given(e):
            return wing_volume(az.hi, bz.hi, z_rate.lo, 1 - 4*z_rate.lo + z[0]*e)

        return midpoint_cap(k, eta, nx, nz, u, v, allowance, core,
                            (x_given, z_given), (x[1], z[1]), midpoint_target)
    x_span = positive(4 * x_rate.lo - ax.hi - bx.hi - x[0] * allowance)
    z_span = positive(4 * z_rate.lo - az.hi - bz.hi - z[0] * allowance)
    if max(x_span, z_span) > 1:
        return F(0)
    norm = (4 * ((1 - x_span / 2)**2 + (1 - z_span / 2)**2)
            + F(196, 73) * (2 + allowance / eta.lo)**2)
    contraction = max(contraction, 1 / root_bounds(norm).hi)
    return (1 - contraction**3) * core + (x_bound + z_bound) / k.lo


def verify(wide, midpoint):
    target, limit, contraction = ((F(119, 50), F(203, 250), F(1, 5)) if wide
                                  else (F(47, 25), F(4, 5), F(3, 14)))
    angle_min = F(1, 8)
    if midpoint:
        target, limit, angle_min = ((F(237, 100), F(331, 400), F(1, 4096)) if wide
                                    else (F(236, 125), F(1637, 2000), F(1, 16)))
    height = Interval(F(7, 9), limit)
    slopes = Interval(angle_min, F(1))
    pending = [((height, slopes, slopes), sign, 0) for sign in (-1, 1)]
    visited = 0
    maximum = F(0)
    while pending:
        box, sign, depth = pending.pop()
        visited += 1
        cap = volume_cap(*box, sign, contraction, target if midpoint else None)
        if cap < target:
            maximum = max(maximum, cap)
            continue
        if depth >= 50:
            raise ArithmeticError(f"uncertified box at depth {depth}")
        axis = max(range(3), key=lambda j: (7 if j == 0 else 1) * (box[j].hi - box[j].lo))
        old = box[axis]
        middle = (old.lo + old.hi) / 2
        for half in (Interval(old.lo, middle), Interval(middle, old.hi)):
            pending.append((box[:axis] + (half,) + box[axis + 1:], sign, depth + 1))
    print(f"{visited} boxes, volume <= {F((maximum * 10**8).__ceil__(), 10**8)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wide-tilt", action="store_true")
    parser.add_argument("--midpoint-caps", action="store_true")
    arguments = parser.parse_args()
    verify(arguments.wide_tilt, arguments.midpoint_caps)

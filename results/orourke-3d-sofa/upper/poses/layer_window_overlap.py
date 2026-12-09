"""Exact four-triple certificate near a centered, vertical polar bridge."""

import argparse
from fractions import Fraction as F
from math import isqrt


ROOT_TWO = F(1414214, 10**6)
HALF = F(1, 2)
HORIZONTAL_ERROR = F(1, 100)
WINDOW_ERROR = F(1, 500)
MIN_INCLINATION = F(999, 1000)
RADIUS = ROOT_TWO * (HALF + HORIZONTAL_ERROR)
STEP = F(1, 4)
TRIPLES = (
    (0, 5, 13, F(19, 20)),
    (2, 10, 15, F(19, 20)),
    (1, 6, 14, F(2, 3)),
    (1, 9, 14, F(2, 3)),
)


def grid(lo, hi, count):
    step = (hi - lo) / count
    for i in range(count):
        yield lo + i * step, lo + (i + 1) * step


def width_integral(x):
    """Integral from zero to x of min(1, 2*(RADIUS-abs(u)))."""
    if x < 0:
        return -width_integral(-x)
    cut = RADIUS - HALF
    if x <= cut:
        return x
    return cut + (x - cut) * (2 * RADIUS - x - cut)


def area(interval):
    lo, hi = interval
    if hi <= lo:
        return F(0)
    return width_integral(hi) - width_integral(lo)


def occupied_window(d, e, residue, index):
    s0 = residue[0] + index * STEP - 2 - e[1]
    s1 = residue[1] + index * STEP - 2 - e[0]
    abs_lo = max(0, s0, -s1)
    abs_hi = max(abs(s0), abs(s1))
    lo = d[0] - ROOT_TWO - 3 * WINDOW_ERROR - abs_hi
    hi = d[1] + 2 * WINDOW_ERROR - abs_lo
    return max(-HALF, lo), min(HALF, hi)


def root_lower(rational):
    scale = 10**6
    return F(isqrt((rational.numerator * scale**2) // rational.denominator), scale)


def weighted_station_sum(areas, target_area):
    collected = [F(0)] * 16
    bound = F(0)
    for i, k, j, weight in TRIPLES:
        t = F(k - i, j - i)
        first = 1 - t
        assert t * first * ((j - i) * STEP + 1) > 1
        coupling = 2 * first * t * root_lower(areas[i] * areas[j])
        collected[k] += weight
        collected[i] += weight * (first**2 + (coupling / areas[i] if coupling else 0))
        collected[j] += weight * (t**2 + (coupling / areas[j] if coupling else 0))
        bound += weight * (target_area(i, k, j, t) + coupling)

    for current, allowed in zip(collected, areas):
        bound += max(0, 1 - current) * allowed
    return min(sum(areas), bound)


def station_cap(d, e, residue):
    windows = [occupied_window(d, e, residue, i) for i in range(16)]
    areas = [area(window) for window in windows]
    if any(hi < lo for lo, hi in windows):
        return F(0)

    def target_area(i, k, j, t):
        lo = (1 - t) * windows[i][0] + t * windows[j][0]
        hi = (1 - t) * windows[i][1] + t * windows[j][1]
        common = area((max(lo, windows[k][0]), min(hi, windows[k][1])))
        return areas[k] + area((lo, hi)) - common

    return weighted_station_sum(areas, target_area)


def end_cap(d, e):
    h = max(0, d[1] - F(3, 2) + 2 * WINDOW_ERROR)
    offset = min(h, max(abs(e[0]), abs(e[1])))
    return RADIUS * (h**2 + offset**2) + h**3 / 3 + h * offset**2


def up(value, scale=10**6):
    return -(-value.numerator * scale // value.denominator)


def certify(alternate):
    counts = (53, 31, 77) if alternate else (56, 28, 64)
    height_bins = list(grid(F(0), STEP, counts[2]))
    height_step = STEP / counts[2]
    largest = F(0)
    for d in grid(F(149, 100), F(48, 25), counts[0]):
        for e in grid(F(-1, 10), F(1, 10), counts[1]):
            clear = height_step * F(sum(up(station_cap(d, e, h)) for h in height_bins), 10**6)
            cap = (clear + end_cap(d, e)) / MIN_INCLINATION
            largest = max(largest, cap)
    result = up(largest)
    print(f"{counts[0] * counts[1]} placement boxes, {counts[2]} height bins, cap {result}/1000000")
    return result < 2300000


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--alternate", action="store_true")
    args = parser.parse_args()
    raise SystemExit(0 if certify(args.alternate) else 1)

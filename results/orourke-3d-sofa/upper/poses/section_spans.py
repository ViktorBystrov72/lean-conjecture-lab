"""Bound the span of a long section by following the two windows in time."""

from bisect import bisect_right
from fractions import Fraction as F
from math import isqrt

from overlap import S, exact_cap, up


def paired_range(pitch, use_diameter_cap=False):
    """Whether the measured yaw range covers all active section gaps."""
    return 37*pitch*pitch <= S*S or (use_diameter_cap and 125*pitch <= 27*S)


def reverse_end_window(pitch, volume=None):
    """Outward enclosure of the incoming length at the last complementary yaw."""
    square = F(pitch*pitch,S*S)
    along, across = square, square
    if volume is not None:
        exit_budget = F(1)/volume**2
        along = min(along,exit_budget)
        across = min(across,exit_budget-along)
    sine_sq = along/(1-across)
    if sine_sq > F(1,2):
        raise ValueError("the complementary yaw range must reach the diagonal")
    scaled = (S*S/(1-sine_sq)).__ceil__()
    root = isqrt(scaled)
    return F(root+(root*root<scaled),S)


def span_caps(events, pitch_end):
    """Return a piecewise constant upper bound on span for each section tail."""
    ordered = sorted(events, key=lambda event: event[0])
    k_lo = isqrt(S*S-pitch_end*pitch_end)
    endpoints = [
        (si, up(S**3, (si-1)*k_lo)+up(S**3, (co-1)*k_lo),
         max(row[0] for row in boxes), max(row[1] for row in boxes))
        for si, co, boxes in ordered
    ]
    comparisons = sorted(
        (early[3]+late[2], max(early[1], late[1]))
        for i, early in enumerate(endpoints) for late in endpoints[i+1:] if early[0] < late[0]
    )
    levels, caps = [], []
    for level, cap in comparisons:
        if caps and cap >= caps[-1]:
            continue
        levels.append(level)
        caps.append(cap)
    return levels, caps


def inverse_span(u, kappa, late_left, upper):
    """Outward bound from the exact one-line envelope up to the late yaw."""
    length = kappa*u/S
    if length**2 >= 8:
        return 0
    if length <= 1+late_left:
        return upper
    shorter = min(length/2, length-late_left)
    n, d = shorter.numerator, shorter.denominator
    root = isqrt((n*n-d*d)*S*S)
    result = (shorter+F(n*S,root))*S/kappa
    return min(upper, result.__ceil__())


def inverse_chord_span(u, upper):
    """Outward bound from the universal chord hole, at clear lengths at least 3.999."""
    if u >= 3*S:
        return 0
    if u <= 2*S:
        return upper
    radicand = up((u+6*S)*S*S,u-2*S)
    root = isqrt(radicand)
    root += root*root<radicand
    return min(upper,up(u*(S+root),4*S))


def span_steps(events, pitch_end, steps, maximum=6*S, late_left=None, chord_spans=False):
    """Apply a span cap to the outer-endpoint band of each selected pose."""
    levels, caps = span_caps(events, pitch_end)
    ordered = sorted(events, key=lambda event: abs(event[0]-event[1]))
    selected = ordered[::max(1, len(ordered)//11)]
    kappa = F(isqrt(S*S-pitch_end*pitch_end), S) if late_left is not None else None
    for u, weight, bound in steps:
        index = bisect_right(levels, u)-1
        span = maximum if index < 0 else min(maximum, caps[index])
        if kappa is not None:
            span = inverse_span(u, kappa, late_left, span)
        if chord_spans:
            span = inverse_chord_span(u,span)
        if span == 0:
            yield u, weight, 0
            continue
        if span < 6*S:
            for si, co, boxes in selected:
                worst = 0
                for a, b, c, d, cu, du in boxes:
                    if u >= a+b:
                        cap = 0
                    elif u < max(a,b):
                        cap = S
                    else:
                        cap = exact_cap(span+a+b-2*u, si*co, c, d, cu, du)
                    worst = max(worst,cap)
                    if worst >= bound:
                        break
                bound = min(bound,worst)
        yield u, weight, bound

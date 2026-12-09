"""Keep a single diagonal intercept throughout a section-tail integral."""

from bisect import bisect_right
from fractions import Fraction as F
from math import isqrt

from overlap import S, up
from section_spans import inverse_chord_span, inverse_span, span_caps
from wing_offsets import band_mass


def diagonal_upper_ranges(events, pitch_limit, steps, late_left, chord_spans=False):
    """Return necessary bounds on the diagonal outer span at each height."""
    c = max(max(a,b) for a,b,*_ in events[-1][2])
    comparisons = []
    for _, _, boxes in events:
        a = max(max(x,y) for x,y,*_ in boxes)
        b = max(min(x,y) for x,y,*_ in boxes)
        comparisons.append((max(c,min(c,a)+min(c,b)),a+b))
    levels, caps = span_caps(events,pitch_limit)
    kappa = F(isqrt(S*S-pitch_limit*pitch_limit),S)
    for u, weight, prior in steps:
        upper = 4*c
        if u >= 2*c:
            prior = 0
        elif u >= c:
            index = bisect_right(levels,u)-1
            span = min(6*S,caps[index]) if index >= 0 else 6*S
            if late_left is not None:
                span = inverse_span(u,kappa,late_left,span)
            if chord_spans:
                span = inverse_chord_span(u,span)
            if not span:
                prior = 0
            else:
                upper = min(upper,span+2*c-u)
                for cutoff, total in comparisons:
                    if u >= cutoff:
                        upper = min(upper,2*c+total-u)
        yield u, weight, prior, upper


def offset_layers(events, pitch_limit, steps, late_left, stride):
    rows = list(diagonal_upper_ranges(events,pitch_limit,steps,late_left))
    return [(rows[i][0], sum(row[1] for row in rows[i:i+stride]), *rows[i][2:])
            for i in range(0, len(rows), stride) if rows[i][2]]


def diagonal_boxes(events, threshold):
    """Enclose the gradient and intercept at each marked diagonal roll."""
    for a, b, xlo, ylo, xhi, yhi in events[-1][2]:
        c = max(a,b)
        g_hi = up(141422*c,S)
        u0, u1 = 2*xlo, up(g_hi*xhi,S)
        v0, v1 = 2*ylo, up(g_hi*yhi,S)
        x, y = (u0+u1)//2, (v0+v1)//2
        epsilon = up((u1-x)+(v1-y),2)
        x, y = max(x,y), min(x,y)
        # If the affine span at this intercept is nonnegative on Q,
        # its integral is already bounded by the threshold.
        start = threshold if 2*threshold >= u1+v1 else threshold-(u1+v1)//2-1
        end = min(3*c,2*c+up(c*(xhi+yhi),141421))
        yield x, y, epsilon, start, end, (xlo, ylo, xhi, yhi)


def intercept_integral(layers, x, y, epsilon, lo, hi, target):
    total = 0
    for u, weight, cap, upper in layers:
        mass = band_mass(2*(u-hi-epsilon),2*(upper-lo+epsilon),x,y)
        total += weight*min(cap,mass)
        if total >= target:
            break
    return total


def offset_cap(events, pitch_limit, steps, threshold, late_left, target,
               intercept_step=2000, stride=4, minimum_intercept=None):
    """Return a volume cap if every diagonal/intercept box excludes target."""
    layers = offset_layers(events, pitch_limit, steps, late_left, stride)
    maximum = 0
    for x, y, epsilon, start, end, _ in diagonal_boxes(events, threshold):
        if minimum_intercept is not None:
            start = max(start, minimum_intercept)
        for lo in range(start,end+1,intercept_step):
            hi = min(end,lo+intercept_step)
            total = intercept_integral(layers, x, y, epsilon, lo, hi, target)
            if total >= target:
                return None
            maximum = max(maximum,total)
    return maximum


def intercept_limits(events, pitch_limit, steps, threshold, late_left, target,
                     result_scale, intercept_step=250, stride=3):
    """Retain an upper intercept for each possible absolute roll ratio."""
    layers = offset_layers(events, pitch_limit, steps, late_left, stride)
    limits = {}
    for x, y, epsilon, start, hi, (xlo, ylo, xhi, yhi) in diagonal_boxes(events, threshold):
        ratio = (ylo*result_scale//xhi, up(yhi*result_scale,xlo))
        while start <= hi:
            lo = max(start, hi-intercept_step)
            if intercept_integral(layers, x, y, epsilon, lo, hi, target) >= target:
                limits[ratio] = max(limits.get(ratio, 0), up(hi*result_scale,S))
                break
            if lo == start:
                break
            hi = lo
    return [(lo, hi, limit) for (lo, hi), limit in sorted(limits.items())]

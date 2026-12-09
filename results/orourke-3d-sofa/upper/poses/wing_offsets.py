"""Exact bounds for the band tails using the compulsory exterior volumes."""

from fractions import Fraction as F
from math import isqrt

from overlap import S, angular_data, exact_cap, up


def positive(x):
    return max(0, x)


def band_mass(low2, high2, a, b):
    """Outward probability in [low2/2, high2/2] for two centered uniform widths."""
    if high2 <= low2:
        return 0
    if not b:
        return min(S, up(S*max(0, min(high2, a)-max(low2, -a)), 2*a))

    def numerator(x):
        return (positive(x+a+b)**2 - positive(x+a-b)**2
                - positive(x-a+b)**2 + positive(x-a-b)**2)

    return min(S, up(S*(numerator(high2)-numerator(low2)), 8*a*b))


def center_floor(a, b, m):
    g_sq = F(a*a+b*b, S*S)
    gamma_sq = g_sq/4-1
    coefficient = F(7, 4)-1/(32*m)
    if coefficient <= 0 or gamma_sq < 0:
        raise ArithmeticError("invalid quadratic majorant")
    mean = (4-F(a+b, 2*S)+2*m-(g_sq-2)/(64*m)
            - gamma_sq/(1024*m*m*coefficient))
    return (S*mean).numerator//(S*mean).denominator


def offset_steps(events, threshold, slab_mass):
    """Yield (left threshold, interval width, upper probability), all scaled by S."""
    m = threshold - slab_mass
    # Each full-body mandatory pose respects the proved atan(1/2) sector bound.
    events = [(sn, cs, [r for r in boxes if 2*r[3] <= r[4]])
              for sn, cs, boxes in events]
    maximum = [(max(r[0] for r in boxes), max(r[1] for r in boxes))
               for _, _, boxes in events]
    top = min(a+b for a, b in maximum)
    profiles = []
    for sn, cs, boxes in events:
        rows = []
        for a, b, c, d, cu, du in boxes:
            mean_lo = center_floor(a, b, m)
            g_lo = S**3//(sn*cs)
            g_hi = isqrt(a*a+b*b)+1
            ranges = [(g_lo*c//S, up(g_hi*cu, S)),
                      (g_lo*d//S, up(g_hi*du, S))]
            (xlo, xhi), (ylo, yhi) = ranges
            x, y = (xlo+xhi)//2, (ylo+yhi)//2
            epsilon = up(xhi-x+yhi-y, 2)
            cuts = sorted((max(a, min(a, A)+min(b, B)), A+B) for A, B in maximum)
            steps = []
            for level, size in cuts:
                if not steps or size < steps[-1][1]:
                    steps.append((level, size))
            rows.append((a+b, c, d, cu, du, x, y, epsilon, mean_lo, steps))
        profiles.append((sn*cs, rows))

    step = S//1000
    for u in range(0, top, step):
        cap = S
        if u*4 > 3*top:
            for sc, rows in profiles:
                worst = 0
                for length, c, d, cu, du, x, y, eps, mean_lo, cuts in rows:
                    if length <= u:
                        continue
                    size = None
                    for cut, val in cuts:
                        if cut > u:
                            break
                        size = val
                    if size is None:
                        worst = S
                        break
                    width = length+size-2*u
                    p = exact_cap(width, sc, c, d, cu, du)
                    if p > worst and 2*mean_lo > size:
                        low2 = 2*u-length-2*mean_lo-2*eps
                        high2 = length+2*size-2*u-2*mean_lo+2*eps
                        p = min(p, band_mass(low2, high2, x, y))
                    worst = max(worst, p)
                    if worst >= cap:
                        break
                cap = min(cap, worst)
        yield u, min(step, top-u), cap


def offset_bound(events, threshold, slab_mass):
    return F(sum(width*probability for _, width, probability in
                 offset_steps(events, threshold, slab_mass)), S*S)


if __name__ == "__main__":
    threshold = F(53, 20)
    events = angular_data(int(threshold*S), include_diagonal=True)
    bound = offset_bound(events, threshold, F(635712367, 250000000))
    print(f"Conditional upper integral {bound}; test threshold {threshold}.")

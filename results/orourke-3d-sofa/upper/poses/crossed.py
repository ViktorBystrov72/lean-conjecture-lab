"""A two-elbow tail certificate under the closed slab-cover hypothesis."""

from fractions import Fraction as F
from math import isqrt

from overlap import S, angular_data, exact_cap, up

TARGET = F(53, 20)


def crossed_bound(events, threshold):
    # The slab-normal dichotomy confines the material gradient to within
    # atan(1/2) of an axis. Retain boxes that could satisfy this inequality.
    events = [(sn, cs, [r for r in boxes if 2*r[3] <= r[4]])
              for sn, cs, boxes in events]
    if not all(boxes for _, _, boxes in events):
        raise ArithmeticError("no surviving orientation")
    maxima = [(max(r[0] for r in boxes), max(r[1] for r in boxes))
              for _, _, boxes in events]
    top = min(a+b for a, b in maxima)
    lookups = []
    for sn, cs, boxes in events:
        reverse = (sn-1)*threshold >= S*S
        entries = []
        for a, b, c, d, cu, du in boxes:
            cuts = sorted((max(a, min(a, A)+min(b, B)), A+B) for A, B in maxima)
            steps = []
            for at, size in cuts:
                if not steps or size < steps[-1][1]:
                    steps.append((at, size))
            # Lower bound on sqrt(cos(2 phi)) for this orientation box.
            normalizer = isqrt(max(3*S*S//5, c*c-du*du))
            entries.append((a+b, c, d, cu, du, normalizer, steps))
        lookups.append((sn*cs, reverse, entries))

    step = S//1000
    # Infinite band width as a sentinel. Any actual normalized band width
    # needed here is much smaller. The sentinel is never used as a finite
    # band in a product estimate.
    infinity = 100*S
    integral = 0
    for u in range(0, top, step):
        cap = S
        if 4*u > 3*top:
            best_lower = best_upper = infinity
            for sc, reverse, entries in lookups:
                worst = worst_width = 0
                for total, c, d, cu, du, normalizer, cuts in entries:
                    if total <= u:
                        continue
                    length = None
                    for cutoff, size in cuts:
                        if cutoff > u:
                            break
                        length = size
                    if length is None:
                        worst = S
                        worst_width = infinity
                        break
                    band = max(0, total+length-2*u)
                    worst = max(worst, exact_cap(band, sc, c, d, cu, du))
                    normalized = up(band*sc, S*normalizer)
                    worst_width = max(worst_width, normalized)
                cap = min(cap, worst)
                best_lower = min(best_lower, worst_width)
                if reverse:
                    best_upper = min(best_upper, worst_width)
            if best_upper < infinity and best_lower < infinity:
                cap = min(cap, up(best_lower*best_upper, S))
        integral += min(top-u, step)*cap
    return F(integral, S*S)


if __name__ == "__main__":
    # 21/8 is the proved sector-exclusion threshold, strictly below TARGET.
    assert TARGET > F(21, 8) and (TARGET*S).denominator == 1
    threshold = int(TARGET*S)
    events = angular_data(threshold, roll_den=256, pitch_den=512, include_diagonal=True)
    bound = crossed_bound(events, threshold)
    print(f"Conditional volume under the slab-cover hypothesis <= {bound}.")
    print(f"Threshold {TARGET}.")
    assert bound < TARGET

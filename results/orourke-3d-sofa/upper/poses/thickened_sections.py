"""Check two rational weighted section bounds from forbidden chord balls."""

from argparse import ArgumentParser
from fractions import Fraction as F

from bridge_end_envelopes import corner_moment, square_ceil, square_floor
from layer_window_overlap import up


ROOT_TWO = F(1414213563, 10**9)
K = F(99, 100)
MIN_BRIDGE_K = F(43, 50)
PAIR_FACTOR = F(189, 100)
CORNER_LIMIT = F(7, 10)
CORNER_THRESHOLDS = (F(3, 20), F(19, 100), F(9, 25))

# Each row specifies two source indices, their target, the section inequality,
# and the thickness and nonnegative multiplier numerators. The columns are
# in the order (left source, target, right source, inequality, thickness, weight).
ROWS_96 = (
    (0, 33, 73, 0, 11, 100000), (0, 34, 73, 0, 59, 13154),
    (0, 32, 74, 0, 22, 80128), (0, 31, 75, 0, 2, 100000),
    (0, 30, 77, 0, 8, 100000), (0, 29, 80, 0, 14, 100000),
    (0, 28, 84, 0, 0, 100000), (0, 27, 92, 0, 20, 100000),
    (1, 37, 73, 1, 0, 54773), (1, 34, 74, 1, 11, 74104),
    (2, 38, 74, 1, 0, 44154), (2, 35, 75, 1, 11, 84121),
    (3, 39, 75, 1, 0, 32117), (3, 36, 76, 1, 11, 84538),
    (4, 40, 76, 1, 0, 54520), (4, 37, 77, 1, 11, 45227),
    (4, 36, 78, 1, 22, 15462), (4, 32, 88, 0, 0, 19872),
    (4, 60, 88, 0, 0, 15879), (5, 41, 77, 1, 0, 70879),
    (5, 38, 78, 1, 11, 55846), (5, 34, 85, 0, 14, 3453),
    (5, 61, 89, 0, 0, 9289), (6, 42, 78, 1, 0, 67317),
    (6, 39, 79, 1, 11, 57080), (7, 43, 79, 1, 0, 80119),
    (7, 40, 80, 1, 11, 34469), (7, 39, 81, 1, 22, 3989),
    (8, 44, 80, 1, 0, 83592), (8, 41, 81, 1, 11, 29121),
    (8, 42, 81, 1, 59, 2724), (8, 40, 82, 1, 22, 7855),
    (8, 39, 83, 1, 2, 6814), (9, 45, 81, 1, 0, 100000),
    (9, 42, 82, 1, 11, 28152), (9, 40, 84, 1, 2, 3156),
    (10, 46, 82, 1, 0, 100000), (10, 43, 83, 1, 11, 19881),
    (10, 44, 83, 1, 59, 9318), (10, 42, 84, 1, 22, 1808),
    (11, 47, 83, 1, 0, 100000), (11, 44, 84, 1, 11, 7091),
)

ROWS_88 = (
    (0, 30, 67, 0, 3, 100000), (0, 31, 67, 0, 60, 34877),
    (0, 29, 68, 0, 6, 100000), (0, 28, 70, 0, 37, 99610),
    (0, 27, 72, 0, 14, 100000), (0, 26, 76, 0, 25, 100000),
    (0, 25, 82, 0, 17, 100000), (1, 34, 67, 1, 0, 63924),
    (1, 31, 68, 1, 3, 65123), (2, 35, 68, 1, 0, 48707),
    (2, 32, 69, 1, 3, 79189), (2, 28, 78, 0, 25, 390),
    (3, 36, 69, 1, 0, 59964), (3, 33, 70, 1, 3, 64935),
    (3, 32, 71, 1, 6, 3815), (4, 37, 70, 1, 0, 51685),
    (4, 34, 71, 1, 3, 36076), (4, 35, 71, 1, 60, 16416),
    (4, 33, 72, 1, 6, 23900), (5, 38, 71, 1, 0, 80994),
    (5, 35, 72, 1, 3, 34877), (5, 55, 81, 0, 25, 16996),
    (6, 39, 72, 1, 0, 60806), (6, 36, 73, 1, 3, 40036),
    (6, 37, 73, 1, 60, 6935), (6, 33, 78, 1, 14, 11165),
    (7, 40, 73, 1, 0, 89690), (7, 37, 74, 1, 3, 40948),
    (8, 41, 74, 1, 0, 95394), (8, 38, 75, 1, 3, 14941),
    (8, 39, 75, 1, 60, 20637), (8, 37, 76, 1, 6, 432),
    (9, 42, 75, 1, 0, 100000), (9, 39, 76, 1, 3, 18556),
    (9, 38, 77, 1, 6, 4065), (10, 43, 76, 1, 0, 100000),
    (10, 40, 77, 1, 3, 10310), (10, 41, 77, 1, 60, 4606),
)


def layer_weights(count, rows):
    left = [F(0)] * (count // 2)
    right = list(left)
    constant = F(0)
    for i, j, k, kind, thickness, multiplier in rows:
        e, m = F(thickness, 10000), F(multiplier, 100000)
        a, b = F(k-j, k-i), F(j-i, k-i)
        gap = F(4*(k-i), count)
        assert 0 <= i < j < k < count and 0 <= e <= 1 and m > 0
        assert kind in (0, 1)
        assert (1 + ROOT_TWO*e)**2 * (a**-2 + b**-2) <= gap**2 - 1
        u, v = (1-e)*a, (1-e)*b
        cross = kind*2*u*v
        for index, coefficient in ((i, u*u+2*e*u+cross), (j, F(1)), (k, v*v+2*e*v+cross)):
            left[min(index, count-1-index)] += m*coefficient
        right[min(j, count-1-j)] += m*(1-e)
        constant += 2*m*(e*(1-e)+cross)

    for i, total in enumerate(left):
        right[i] += max(0, 1-total)
    return right, constant


def polar_area(k):
    return 1 - (1 + k - ROOT_TWO)**2/(2*k)


def corner_primitive(offset):
    x = min(offset, CORNER_LIMIT)
    peak = CORNER_LIMIT**2 - sum((CORNER_LIMIT-h)**2 for h in CORNER_THRESHOLDS)/2
    cuts = sum(max(F(0), x-h)**3 for h in CORNER_THRESHOLDS)
    return (x**3 - cuts/2)/3 + (offset-x)*peak


def drift_cap(count, weights, base_cap, lo, hi, shortening, root_scale):
    total = base_cap + count*(1-base_cap/4)*shortening
    slope = square_floor(2*(1-hi**2), root_scale)
    if slope == 0:
        return total*polar_area(lo)
    half_trim = shortening/2
    step = F(4, count)
    loss = F(0)
    for i, weight in enumerate(weights):
        lower = 2-(i+1)*step+half_trim
        upper = 2-i*step-half_trim
        loss += weight*(corner_primitive(slope*upper)-corner_primitive(slope*lower))/slope
    return total*polar_area(lo) - PAIR_FACTOR*loss


def drift_cover(count, weights, cap, shortening, threshold, splits, root_scale):
    assert CORNER_LIMIT**2 - sum((CORNER_LIMIT-h)**2 for h in CORNER_THRESHOLDS)/2 == F(1509, 10000)
    assert (PAIR_FACTOR/(4-PAIR_FACTOR))**2 < 1 - F(1509, 10000)/F(4, 5)
    pending = list(zip(splits, splits[1:]))
    leaves = 0
    peak = F(0)
    while pending:
        lo, hi = pending.pop()
        value = drift_cap(count, weights, cap, lo, hi, shortening, root_scale)
        if value < threshold:
            leaves += 1
            peak = max(peak, value)
            continue
        assert hi-lo > F(1, 10**7), (lo, hi, value)
        middle = (lo+hi)/2
        pending.extend(((lo, middle), (middle, hi)))
    print(f"Clear length >= {4-shortening}, k >= {splits[0]}, {leaves} inclination intervals, "
          f"clear volume <= {up(peak, 10**7)}/10000000.")


def end_angle_cover(lo, hi, target, alternate, intercept, length):
    kap = F(987, 1000)
    g_max = 1/kap
    g2_max = F(717, 1000)
    assert g_max**2 < 2*g2_max**2
    root_scale = 10**11 if alternate else 10**10
    correction = F(15976, 100000)/kap + square_ceil(1-lo**2, root_scale)/lo
    base = intercept - length/hi
    pending = [(F(0), g2_max, F(0), correction)]
    peak = F(0)
    leaves = 0
    while pending:
        g_lo, g_hi, w_lo, w_hi = pending.pop()
        a_lo = max(g_lo, square_floor(1-g_hi**2, root_scale))
        a_hi = square_ceil(g_max**2-g_lo**2, root_scale)
        w2_hi = square_ceil(correction**2-w_lo**2, root_scale)
        head = base + max(a_hi, w_hi) + max(g_hi, w2_hi)
        a, b = sorted((max(0, a_lo-w_hi), max(0, g_lo-w2_hi)), reverse=True)
        cap = corner_moment(head, a, b) if a else max(0, head)
        if cap < target:
            leaves += 1
            peak = max(peak, cap)
            continue
        g_width, w_width = g_hi-g_lo, w_hi-w_lo
        if max(g_width, w_width) < F(1, 16000):
            return None
        if g_width >= w_width*(F(5, 4) if alternate else 1):
            middle = (g_lo+g_hi)/2
            pending.extend(((g_lo, middle, w_lo, w_hi), (middle, g_hi, w_lo, w_hi)))
        else:
            middle = (w_lo+w_hi)/2
            pending.extend(((g_lo, g_hi, w_lo, middle), (g_lo, g_hi, middle, w_hi)))
    return peak, leaves


def prove_intercept(count, weights, cap, alternate, intercept=F(31, 10), shortening=F(0)):
    middle = F(23, 25) if alternate else F(19, 20)
    pending = [(MIN_BRIDGE_K, middle), (middle, K), (K, F(1))]
    root_scale = 10**11 if alternate else 10**10
    inclination_count = angle_count = 0
    peak = F(0)
    threshold = F(22999999, 10**7)
    while pending:
        lo, hi = pending.pop()
        clear = drift_cap(count, weights, cap, lo, hi, shortening, root_scale)
        room = threshold - clear
        end = end_angle_cover(lo, hi, room, alternate, intercept, 4-shortening) if room > 0 else None
        if end is not None:
            end_cap, leaves = end
            inclination_count += 1
            angle_count += leaves
            peak = max(peak, clear+end_cap)
            continue
        assert hi-lo > F(1, 10**7), (lo, hi)
        middle = (lo+hi)/2
        pending.extend(((lo, middle), (middle, hi)))
    print(f"Clear length >= {4-shortening}, intercept <= {intercept}, "
          f"{inclination_count} inclination intervals and {angle_count} end-cap boxes, "
          f"total volume <= {up(peak, 10**7)}/10000000.")


def prove(alternate):
    size, rows, bound = (88, ROWS_88, F(1071, 400)) if alternate else (96, ROWS_96, F(669, 250))
    assert 2 < ROOT_TWO**2 and ROOT_TWO < 1+K
    weights, constant = layer_weights(size, rows)
    cap = F(4, size)*(2*sum(weights)+constant)
    print(f"{size} stations, clear-volume coefficient <= {up(cap, 10**8)}/100000000.")
    assert cap < bound
    area = polar_area(K)
    threshold = F(23, 10)
    assert K*(threshold-bound*area) > F(7, 100)
    assert K*(threshold-(bound + size*(1-bound/4)/1000)*area) > F(9, 200)
    root_scale = 10**11 if alternate else 10**10
    splits = (MIN_BRIDGE_K, F(22, 25), F(19, 20), K, F(1)) if alternate else (MIN_BRIDGE_K, F(1))
    for shortening, limit in ((F(0), F(1109, 500)), (F(1, 1000), F(449, 200))):
        drift_cover(size, weights, cap, shortening, limit, splits, root_scale)
    prove_intercept(size, weights, cap, alternate)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--alternate", action="store_true")
    prove(parser.parse_args().alternate)

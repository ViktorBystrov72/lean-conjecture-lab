"""Exact volume enclosure for the reflected-wing example in WING_MATCHING.md."""

from fractions import Fraction as F
from itertools import product
from math import isqrt


# Wall rows are (longitudinal, transverse 1, transverse 2, constant).
ERROR = F(1, 10**6) + F(1, 10**12)
ROOT_TWO = F(1414213562373, 10**12)
ROOT_HALF = F(707106781187, 10**12)
CENTER = -F(17, 50)
BLOCK = [(F(-3), F(3)), (F(-1, 2), F(1, 2)), (F(-1, 2), F(1, 2))]


def below(row, top):
    a, b, c, d = row
    return -a, -b, -c, top - d


def shifted(rows, slack):
    return [(a, b, c, d + slack) for a, b, c, d in rows]


def plus(a, b):
    return tuple(x + y for x, y in zip(a, b))


def minus(a, b):
    return tuple(x - y for x, y in zip(a, b))


def value(row, p):
    a, b, c = row
    return a * p[0] + b * p[1] + c


def clip(polygon, row):
    if not polygon:
        return []
    out = []
    left = polygon[-1]
    vl = value(row, left)
    for right in polygon:
        vr = value(row, right)
        if (vl < 0 < vr) or (vr < 0 < vl):
            ratio = vl / (vl - vr)
            out.append(tuple(x + ratio * (y - x) for x, y in zip(left, right)))
        if vr >= 0:
            out.append(right)
        left, vl = right, vr
    return out


def integral(polygon, row):
    if len(polygon) < 3:
        return F(0)
    base = polygon[0]
    total = F(0)
    for p, q in zip(polygon[1:], polygon[2:]):
        x, y = minus(p, base)
        z, w = minus(q, base)
        total += abs(x * w - y * z) * (value(row, base) + value(row, p) + value(row, q)) / 6
    return total


def volume(rows):
    square = list(product((F(-1, 2), F(1, 2)), repeat=2))
    square[2], square[3] = square[3], square[2]
    lower = {(0, 0, F(-3))}
    upper = {(0, 0, F(3))}
    for a, b, c, d in rows:
        if a:
            (lower if a > 0 else upper).add((-F(b, a), -F(c, a), -F(d, a)))
        else:
            square = clip(square, (b, c, d))
    total = F(0)
    for low in lower:
        polygon = square
        for other in lower - {low}:
            polygon = clip(polygon, minus(low, other))
        for high in upper:
            strip = polygon
            for other in upper - {high}:
                strip = clip(strip, minus(other, high))
            height = minus(high, low)
            total += integral(clip(strip, height), height)
    return total


def reflect(row):
    a, b, c, d = row
    return -a, -b, -c, d + 2 * CENTER * b


def box_rows(ranges):
    rows = []
    for i, (lo, hi) in enumerate(ranges):
        axis = tuple(int(i == j) for j in range(3)) + (0,)
        rows.extend([plus(axis, (0, 0, 0, -lo)), below(axis, hi)])
    return rows


def masks(span):
    d, k = F(900, 5081), F(4919, 5081)
    assert 2 * d**2 + k**2 == 1
    x = (d, ROOT_HALF, k * ROOT_HALF, F(2, 5))
    y = (k, 0, -ROOT_TWO * d, F(3))
    z = (d, -ROOT_HALF, k * ROOT_HALF, F(3, 5))
    entry = [below(x, 0), y, below(y, 1), z, below(z, 1)]
    core = [x, below(x, 1), y, below(y, 6), z, below(z, 1)]
    exit_ = [x, below(x, 1), plus(y, (0, 0, 0, -5)), below(y, 6),
             plus(z, (0, 0, 0, -1))]
    left = [(1, -1, 0, span / 2), (-1, 1, 0, ROOT_TWO - span / 2)]
    right = [(1, 1, 0, ROOT_TWO - span / 2), (-1, -1, 0, span / 2)]
    return (entry, core, exit_), (left, right)


def mask_volume(regions, windows, slack, span_error=F(0)):
    left, right = (shifted(rows, slack + span_error) for rows in windows)
    total = F(0)
    for region in regions:
        walls = shifted(region, slack)
        total += volume(walls + left) + volume(walls + right) - volume(walls + left + right)
    return total


def match_volume(regions, windows, half):
    entry, _, exit_ = regions
    left, right = windows
    source = [(F(-23, 10), -half), (CENTER - F(1, 10), CENTER + F(1, 10)),
              (F(-7, 50), F(7, 50))]
    matched = (box_rows(source) + shifted(entry + left, -ERROR)
               + list(map(reflect, box_rows(BLOCK) + shifted(exit_ + right, -ERROR))))
    return volume(matched)


def radical(value):
    scale = 10**12
    floor = isqrt(value.numerator * scale**2 // value.denominator)
    return F(floor, scale), F(floor + 1, scale)


def core_loss(core, windows, half, positive):
    left, right = windows
    negative = [(-positive[0][1], -positive[0][0]), *positive[1:]]
    for ranges, diagonal in [(positive, right), (negative, left)]:
        for s, u, v in product(*ranges):
            assert all(a*s + b*u + c*v + e >= 0
                       for a, b, c, e in shifted(core + diagonal, -ERROR))

    # All reflected chords in the source make a small angle to the s-axis.
    sine = radical(F(1, 10)**2 + F(7, 50)**2)[1] / half
    cosine = radical(1 - sine**2)[0]
    du = max(abs(u - CENTER) for u in positive[1])
    dv = max(map(abs, positive[2]))
    transverse = radical(du**2 + dv**2)[1]
    a_min = positive[0][0] * cosine - transverse * sine
    a_max = positive[0][1] + transverse * sine
    radius = positive[0][1] * sine + transverse
    assert 0 < a_min <= a_max < half

    # Use the yaw with half-angle tangent 13/50, or its complement.
    horizontal = radical(1 - 1 / (2 * half)**2)[0]
    p, q = horizontal * F(2331, 2669), horizontal * F(1300, 2669)
    px, py = radical(1 - p**2)[1], radical(1 - q**2)[1]
    assert half * min(p, q) * 2 > 1
    assert (half - a_max) * p - radius * px > 1
    assert (half + a_min) * q - radius * py > 1

    return 2 * (positive[0][1] - positive[0][0]) * (positive[1][1] - positive[1][0]) * (
        positive[2][1] - positive[2][0])


def prove():
    rounding = F(1, 10**12)
    assert ROOT_TWO**2 < 2 < (ROOT_TWO + rounding)**2
    assert 2 * (ROOT_HALF - rounding)**2 < 1 < 2 * (ROOT_HALF + rounding)**2
    regions, windows = masks(F(15, 4))
    low, high = (mask_volume(regions, windows, slack) for slack in (-ERROR, ERROR))
    assert F(188841, 10**5) < low <= high < F(188845, 10**5)
    half = F(53, 25)
    overlap = match_volume(regions, windows, half)
    assert overlap > F(1, 400)
    positive = [(F(65, 100), F(713, 1000)), (F(-188, 1000), F(-103, 1000)),
                (F(-11, 100), F(11, 100))]
    removed = core_loss(regions[1], windows, half, positive)
    assert removed == F(11781, 5 * 10**6) and removed < overlap
    assert high - removed < F(1887, 1000)
    print("Static volume is between 1.88841 and 1.88845.")
    print("Reflected overlap exceeds 1/400.")
    print(f"Certified excluded core volume is {removed}.")
    print("Passable volume in this neighborhood is below 1887/1000.")


def prove_nested():
    regions, windows = masks(F(93, 25))
    low, high = (mask_volume(regions, windows, slack) for slack in (-ERROR, ERROR))
    assert F(188989, 10**5) < low <= high < F(188994, 10**5)
    first_half, second_half = F(53, 25), F(421, 200)
    first_match = match_volume(regions, windows, first_half)
    second_match = match_volume(regions, windows, second_half)
    first_threshold, second_threshold = F(17, 10**4), F(1, 400)
    assert first_threshold < first_match < F(18, 10**4) and second_threshold < second_match
    first_box = [(F(635, 1000), F(713, 1000)), (F(-188, 1000), F(-103, 1000)),
                 (F(-11, 100), F(11, 100))]
    second_box = [(F(65, 100), F(68, 100)), (F(-175, 1000), F(-11, 100)),
                  (F(-1, 10), F(1, 10))]
    assert all(a <= c <= d <= b for (a, b), (c, d) in zip(first_box, second_box))
    first_removed = core_loss(regions[1], windows, first_half, first_box)
    second_removed = core_loss(regions[1], windows, second_half, second_box)
    loss = min(first_removed, first_threshold + second_removed, second_threshold)
    assert loss == F(31, 12500) and high - loss < F(18875, 10000)
    print("Two nested core tests give passable volume below 1.8875 at span 93/25.")


def translate(rows, offset):
    s, u, v = offset
    return [(a, b, c, d + a*s + b*u + c*v) for a, b, c, d in rows]


def triple_loss(regions, windows, end, middle, span_error):
    entry, core, exit_ = (shifted(rows, -ERROR) for rows in regions)
    left, right = (shifted(rows, -ERROR - span_error) for rows in windows)
    return volume(entry + left
                  + translate(box_rows(BLOCK) + exit_ + right, end)
                  + translate(box_rows(BLOCK) + core + right, middle))


def prove_translated_interval():
    end = (F(213, 50), F(0), F(-1, 25))
    middle = (F(143, 50), F(19, 100), F(0))
    squared_length = sum(x**2 for x in end)
    t = sum(a*b for a, b in zip(end, middle)) / squared_length
    assert 3**2 < squared_length and F(1, 2) < t < 1
    radius = radical(sum(x**2 for x in middle) - squared_length*t**2)[1]
    reach = radical(squared_length - 1)[0]
    x, y = reach*F(2331, 2669), reach*F(1300, 2669)
    wall_x, wall_y = radical(1-x**2/squared_length)[1], radical(1-y**2/squared_length)[1]
    assert min(x, y) > 1
    assert (1-t)*x > 1 + radius*wall_x and t*y > 1 + radius*wall_y

    threshold = F(1888, 1000)
    todo = [(F(18, 5), F(39, 10), 0)]
    count = 0
    largest = F(0)
    while todo:
        lo, hi, depth = todo.pop()
        mid = (lo + hi) / 2
        regions, windows = masks(mid)
        span_error = (hi - lo) / 4
        cap = (mask_volume(regions, windows, ERROR, span_error)
               - triple_loss(regions, windows, end, middle, span_error))
        if cap < threshold:
            largest = max(largest, cap)
            count += 1
            continue
        assert depth < 12
        todo.extend([(lo, mid, depth + 1), (mid, hi, depth + 1)])
    out = (largest * 10**9).__ceil__()
    print(f"Translated triples on {count} span intervals give volume at most {out}/10^9.")


if __name__ == "__main__":
    prove()
    prove_nested()
    prove_translated_interval()

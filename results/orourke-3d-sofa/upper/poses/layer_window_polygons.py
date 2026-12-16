"""Exact polygon certificate for a tilted common bridge and diagonal mask."""

import argparse
from fractions import Fraction as F
from itertools import combinations, product

from layer_window_overlap import STEP, grid, up, weighted_station_sum
from wing_matching import ROOT_HALF, ROOT_TWO, below, clip, minus, plus, value, volume


SQUARE = [(F(-1, 2), F(-1, 2)), (F(1, 2), F(-1, 2)),
          (F(1, 2), F(1, 2)), (F(-1, 2), F(1, 2))]
ROUNDING = F(1, 10**10)
ROW_ERROR = F(1, 1000) + ROUNDING
K = F(399, 401)
NOMINAL_SPAN = F(19, 10)


def model(spans=(NOMINAL_SPAN, NOMINAL_SPAN)):
    dx, dz = F(24, 401), F(32, 401)
    xx = 1 + dx**2 / (K * (1 + K))
    zz = 1 + dz**2 / (K * (1 + K))
    xz = dx * dz / (K * (1 + K))
    x = (dx / K, (xx - xz) * ROOT_HALF, (xx + xz) * ROOT_HALF, F(1, 2) - 3 * dx / K)
    z = (dz / K, (xz - zz) * ROOT_HALF, (xz + zz) * ROOT_HALF, F(1, 2) - 3 * dz / K)
    s = (1 / K, (dx - dz) * ROOT_HALF / K, (dx + dz) * ROOT_HALF / K, -3 / K)
    h1, h2 = -F(2491, 2509), -F(300, 2509)
    q, stretch = F(2800, 39951), F(40049, 39951)
    f = minus(s, (0, -q * h2, q * h1, 0))
    outer_radius = (0, stretch * h1, stretch * h2, spans[1])
    inner_radius = (0, stretch * h1, stretch * h2, spans[0])
    c = ROOT_TWO * stretch
    shared = (below(x, 1), z, plus(outer_radius, f), minus(outer_radius, f))
    regions = (shared + (below(z, 1),), shared + (below(z, 1), x), shared + (x,))
    windows = (below(plus(inner_radius, f), c), below(minus(inner_radius, f), c))
    return x, z, regions, windows


X, Z, REGIONS, WINDOWS = model()


def cut(polygon, row, heights, slack):
    slope, u, v, bias = row
    offset = max(slope * heights[0], slope * heights[1])
    return clip(polygon, (u, v, bias + offset + slack))


def slice_pieces(heights, rows, windows, slack):
    section = SQUARE
    for row in rows:
        section = cut(section, row, heights, slack)
    return [cut(section, row, heights, slack) for row in windows]


def polygon_area(poly):
    if not poly:
        return F(0)
    cross_sum = sum(x * w - y * z for (x, y), (z, w) in zip(poly, poly[1:] + poly[:1]))
    return abs(cross_sum) / 2


def convex_hull(points):
    ordered = sorted(set(points))
    if len(ordered) <= 2:
        return ordered

    def chain(sequence):
        side = []
        for p in sequence:
            while len(side) >= 2:
                a, b = side[-2:]
                cross = (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])
                if cross > 0:
                    break
                side.pop()
            side.append(p)
        return side[:-1]

    return chain(ordered) + chain(reversed(ordered))


def union_area(pieces):
    polygons = [poly for poly in pieces if polygon_area(poly) > 0]
    boundaries = []
    for poly in polygons:
        edges = []
        for (x, y), (a, b) in zip(poly, poly[1:] + poly[:1]):
            dx, dy = a - x, b - y
            edges.append((-dy, dx, dy*x - dx*y))
        boundaries.append(edges)

    result = F(0)
    for size in range(1, len(polygons) + 1):
        for indices in combinations(range(len(polygons)), size):
            section = polygons[indices[0]]
            for other in indices[1:]:
                for row in boundaries[other]:
                    section = clip(section, row)
            result += (-1)**(size-1) * polygon_area(section)
    return result


def clear_cap(bins, rows, windows, slack):
    total = 0
    for a, b in grid(F(1), F(1) + STEP, bins):
        pieces = [slice_pieces((a + STEP*i, b + STEP*i), rows, windows, slack)
                  for i in range(16)]
        if any(not any(polys) for polys in pieces):
            continue
        areas = [union_area(polys) for polys in pieces]

        def target_area(i, k, j, t):
            averages = []
            for p, q in product(pieces[i], pieces[j]):
                averages.append(convex_hull([((1-t)*u+t*x, (1-t)*v+t*z)
                                              for (u,v), (x,z) in product(p, q)]))
            return union_area(pieces[k] + averages)

        total += up(weighted_station_sum(areas, target_area))
    return STEP * F(total, bins * 10**6)


def exact_region_volume(regions, slack, walls, windows):
    def shift(row):
        s, u, v, height = row
        return s, u, v, height + 3*s + slack

    left, right = tuple(shift(row) for row in windows)
    total = F(0)
    for region, lo, hi in regions:
        rows = tuple(shift(row) for row in walls[region])
        rows += ((1, 0, 0, 3-lo), (-1, 0, 0, hi-3))
        total += volume(rows + (left,)) + volume(rows + (right,)) - volume(rows + (left, right))
    return total


def check_witnesses():
    points = ((0, F(97, 100), -F(5, 12), -F(1, 3), (0,), (below(X, 0),)),
              (1, F(1), -F(5, 12), F(0), (0,), ()),
              (1, F(3), F(49, 100), F(2, 25), (0, 1), ()),
              (1, F(5), -F(5, 12), F(0), (1,), ()),
              (2, F(503, 100), -F(5, 12), F(1, 3), (1,), (minus(Z, (0, 0, 0, 1)),)))
    for region, y, u, v, indices, extra in points:
        def at_point(row):
            slope, a, b, offset = row
            return value((a, b, offset + slope*y), (u, v))
        assert all(at_point(row) > ROUNDING for row in REGIONS[region] + extra)
        assert all(at_point(WINDOWS[i]) > ROUNDING for i in indices)


def certify(alternate):
    check_witnesses()
    outside = ((0, 0, 1), (2, 5, 6))
    core_bins = 139 if alternate else 127
    clear = clear_cap(core_bins, REGIONS[1], WINDOWS, ROW_ERROR)
    total = (clear + exact_region_volume(outside, ROW_ERROR, REGIONS, WINDOWS)) / F(99, 100)
    raw = exact_region_volume(outside + ((1, 1, 5),), -ROUNDING, REGIONS, WINDOWS) / K
    print(f"Nominal raw volume above {(-up(-raw))}/1000000, passing-volume cap {up(total)}/1000000")
    return raw > F(23, 10) and total < F(23, 10)


def certify_intercepts(alternate):
    spans, core_bins = (43, 73) if alternate else (40, 64)
    slack = F(1, 125) + ROUNDING
    outside = ((0, 0, 1), (2, 5, 6))
    largest = F(0)
    for interval in grid(F(4, 3), F(2), spans):
        _, _, walls, windows = model(interval)
        raw = exact_region_volume(outside + ((1, 1, 5),), slack, walls, windows)
        if raw < F(23, 10) * F(99, 100):
            cap = raw
        else:
            clear = clear_cap(core_bins, walls[1], windows, slack)
            ends = exact_region_volume(outside, slack, walls, windows)
            cap = min(raw, clear + ends)
        largest = max(largest, cap / F(99, 100))
    print(f"{spans} intercept intervals, {core_bins} height bins, cap {up(largest)}/1000000")
    return largest < F(23, 10)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--alternate", action="store_true")
    parser.add_argument("--all-intercepts", action="store_true")
    args = parser.parse_args()
    check = certify_intercepts if args.all_intercepts else certify
    raise SystemExit(0 if check(args.alternate) else 1)

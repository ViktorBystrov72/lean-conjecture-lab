#!/usr/bin/env python3
"""Floating-point scan of inner ellipsoids from the padded chord theorem.

The theorem gives an empty ellipsoid with semiaxes 7D/40 and D/8, padded by a
ball of radius D/4-1. The inner ellipsoid used here has semiaxes 17D/40-1 and
3D/8-1. Lean proves that this inner ellipsoid lies in the padded set. This scan
is still hypothesis evidence: it uses random contact samples and a finite grid.
"""

from __future__ import annotations

import math
import random


def inner_ellipsoids(points: tuple[tuple[float, float, float], ...]):
    pairs = ((0, 1), (0, 3), (2, 1), (2, 3))
    result = []
    for i, j in pairs:
        p, q = points[i], points[j]
        delta = tuple(q[t] - p[t] for t in range(3))
        diameter = math.sqrt(sum(v * v for v in delta))
        axis = tuple(v / diameter for v in delta)
        center = tuple((p[t] + q[t]) / 2.0 for t in range(3))
        major = 17.0 * diameter / 40.0 - 1.0
        minor = 3.0 * diameter / 8.0 - 1.0
        result.append((axis, center, major, minor))
    return tuple(result)


def worst_gap(ellipsoids, grid):
    worst, where = -math.inf, None
    for x in grid:
        for z in grid:
            gaps = []
            for axis, center, major, minor in ellipsoids:
                v = (x - center[0], 3.0 - center[1], z - center[2])
                parallel = sum(v[i] * axis[i] for i in range(3))
                norm_sq = sum(t * t for t in v)
                perpendicular_sq = norm_sq - parallel * parallel
                gaps.append(parallel * parallel / major**2
                            + perpendicular_sq / minor**2 - 1.0)
            gap = min(gaps)
            if gap > worst:
                worst, where = gap, (x, z)
    return worst, where


def contact_points(c, d, alpha, beta, k):
    sx = c * (1.0 - beta * k)
    rz = 1.0 - d + alpha * k * d
    return (
        (0.0, 1.0, 1.0 - d),
        (c, 5.0, 1.0),
        (1.0, 1.0 - alpha, rz),
        (sx, 5.0 + beta, 0.0),
    )


def main() -> None:
    rng = random.Random(20261204)
    trials = 12_000
    grid = tuple(i / 20.0 for i in range(21))
    feasible = 0
    failures = 0
    worst = (-math.inf, None)

    for _ in range(trials):
        c = rng.uniform(0.3, 0.7)
        d = rng.uniform(0.3, 0.7)
        alpha = rng.uniform(3.0 / 37.0, 1.0)
        beta = rng.uniform(3.0 / 37.0, 1.0)
        lam, mu = c / alpha, d / beta
        if lam + mu > 4.0:
            continue
        k_lo = max((1.0 - 1.0 / c) / beta, -(1.0 - d) / (alpha * d))
        k_hi = min(1.0 / beta, 1.0 / alpha)
        if k_lo > k_hi:
            continue
        k = rng.uniform(k_lo, k_hi)
        balance = (
            lam + mu
            - 2.0 * k * (c * c + d * d)
            - 2.0 * k**3 * c * c * d * d
            + k * k * (lam * d * d + mu * c * c - 4.0 * (c * c + d * d))
        )
        if balance < 0.0:
            continue
        points = contact_points(c, d, alpha, beta, k)
        if not (0.0 <= points[3][0] <= 1.0 and 0.0 <= points[2][2] <= 1.0):
            continue
        feasible += 1
        gap, location = worst_gap(inner_ellipsoids(points), grid)
        if gap > worst[0]:
            worst = (gap, (c, d, alpha, beta, k, location))
        if gap > 1e-9:
            failures += 1

    print(f"feasible contact samples: {feasible}; grid: {len(grid)}x{len(grid)}")
    print(f"uncovered samples: {failures}; worst maximum gap: {worst}")

    endpoint = (0.7, 259.0 / 859.0, 0.6, 0.111, -1000.0 / 259.0)
    endpoint_gap = worst_gap(inner_ellipsoids(contact_points(*endpoint)), grid)
    print(f"exact endpoint sample, y=3: {endpoint_gap}")


if __name__ == "__main__":
    main()

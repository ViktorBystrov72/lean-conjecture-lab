#!/usr/bin/env python3
"""Floating-point scan of chord-disk coverage at contact-dependent heights.

This is hypothesis evidence only. It samples the necessary interior contact
conditions and checks a finite spatial grid; it proves neither continuum
coverage nor existence of a passing body.
"""

from __future__ import annotations

import math
import random


def section_worst_gap(
    centers: tuple[tuple[float, float, float], ...],
    ball_radius_sq: tuple[float, ...],
    height: float,
    grid: tuple[float, ...],
) -> tuple[float, tuple[float, float]]:
    """Return max over grid points of distance-to-nearest-disk squared gap."""
    sections = tuple(
        radius_sq - (height - center_y) ** 2
        for radius_sq, (_, _, center_y) in zip(ball_radius_sq, centers)
    )
    worst_gap = -math.inf
    worst_point = (0.0, 0.0)
    for x in grid:
        for z in grid:
            gap = min(
                (x - center_x) ** 2 + (z - center_z) ** 2 - radius_sq
                for (center_x, center_z, _), radius_sq in zip(centers, sections)
            )
            if gap > worst_gap:
                worst_gap, worst_point = gap, (x, z)
    return worst_gap, worst_point


def main() -> None:
    rng = random.Random(20261204)
    trials = 12_000
    grid = tuple(i / 20.0 for i in range(21))
    plane_names = ("y3", "ps_midpoint", "rq_midpoint", "rs_midpoint")
    failures = {name: 0 for name in (*plane_names, "best_of_four")}
    worst = {name: (-math.inf, None) for name in (*plane_names, "best_of_four")}
    feasible = 0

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
        second_order = (
            lam
            + mu
            - 2.0 * k * (c * c + d * d)
            - 2.0 * k**3 * c * c * d * d
            + k
            * k
            * (lam * d * d + mu * c * c - 4.0 * (c * c + d * d))
        )
        if second_order < 0.0:
            continue

        sx = c * (1.0 - beta * k)
        rz = 1.0 - d + alpha * k * d
        if not (0.0 <= sx <= 1.0 and 0.0 <= rz <= 1.0):
            continue
        feasible += 1

        centers = (
            (c / 2.0, 1.0 - d / 2.0, 3.0),
            (sx / 2.0, (1.0 - d) / 2.0, 3.0 + beta / 2.0),
            ((1.0 + c) / 2.0, (1.0 + rz) / 2.0, 3.0 - alpha / 2.0),
            ((1.0 + sx) / 2.0, rz / 2.0, 3.0 + (beta - alpha) / 2.0),
        )
        chord_sq = (
            16.0 + c * c + d * d,
            sx * sx + (4.0 + beta) ** 2 + (1.0 - d) ** 2,
            (1.0 - c) ** 2 + (4.0 + alpha) ** 2 + (1.0 - rz) ** 2,
            (1.0 - sx) ** 2 + (4.0 + alpha + beta) ** 2 + rz * rz,
        )
        ball_radius_sq = tuple((3.0 * math.sqrt(length) / 8.0 - 1.0) ** 2
                               for length in chord_sq)
        heights = (
            3.0,
            3.0 + beta / 2.0,
            3.0 - alpha / 2.0,
            3.0 + (beta - alpha) / 2.0,
        )
        gaps = {
            name: section_worst_gap(centers, ball_radius_sq, height, grid)
            for name, height in zip(plane_names, heights)
        }
        best_gap, best_point = min(gaps.values(), key=lambda item: item[0])
        gaps["best_of_four"] = (best_gap, best_point)

        for name, (gap, point) in gaps.items():
            if gap > worst[name][0]:
                worst[name] = (
                    gap,
                    (c, d, alpha, beta, k, sx, rz, point),
                )
            if gap > 1e-9:
                failures[name] += 1

    print(f"feasible contact samples: {feasible}; section grid: {len(grid)}x{len(grid)}")
    for name in (*plane_names, "best_of_four"):
        print(f"{name}: failures={failures[name]}, worst sample={worst[name]}")

    c, d, alpha, beta, k = (
        7.0 / 10.0,
        10000000.0 / 33257403.0,
        641.0 / 1000.0,
        2839.0 / 25000.0,
        -36283.0 / 10000.0,
    )
    sx = c * (1.0 - beta * k)
    rz = 1.0 - d + alpha * k * d
    centers = (
        (c / 2.0, 1.0 - d / 2.0, 3.0),
        (sx / 2.0, (1.0 - d) / 2.0, 3.0 + beta / 2.0),
        ((1.0 + c) / 2.0, (1.0 + rz) / 2.0, 3.0 - alpha / 2.0),
        ((1.0 + sx) / 2.0, rz / 2.0, 3.0 + (beta - alpha) / 2.0),
    )
    chord_sq = (
        16.0 + c * c + d * d,
        sx * sx + (4.0 + beta) ** 2 + (1.0 - d) ** 2,
        (1.0 - c) ** 2 + (4.0 + alpha) ** 2 + (1.0 - rz) ** 2,
        (1.0 - sx) ** 2 + (4.0 + alpha + beta) ** 2 + rz * rz,
    )
    radius_sq = tuple((3.0 * math.sqrt(length) / 8.0 - 1.0) ** 2
                      for length in chord_sq)
    heights = (3.0, 3.0 + beta / 2.0, 3.0 - alpha / 2.0,
               3.0 + (beta - alpha) / 2.0)
    sample_gaps = tuple(section_worst_gap(centers, radius_sq, height, grid)[0]
                        for height in heights)
    print(f"rational boundary sample: y=3 gap={sample_gaps[0]:.12g}; "
          f"best shifted-height grid gap={min(sample_gaps):.12g}")

    c, d, alpha, beta, k = 7.0 / 10.0, 259.0 / 859.0, 3.0 / 5.0, 111.0 / 1000.0, -1000.0 / 259.0
    sx = c * (1.0 - beta * k)
    rz = 1.0 - d + alpha * k * d
    centers = (
        (c / 2.0, 1.0 - d / 2.0, 3.0),
        (sx / 2.0, (1.0 - d) / 2.0, 3.0 + beta / 2.0),
        ((1.0 + c) / 2.0, (1.0 + rz) / 2.0, 3.0 - alpha / 2.0),
        ((1.0 + sx) / 2.0, rz / 2.0, 3.0 + (beta - alpha) / 2.0),
    )
    chord_sq = (
        16.0 + c * c + d * d,
        sx * sx + (4.0 + beta) ** 2 + (1.0 - d) ** 2,
        (1.0 - c) ** 2 + (4.0 + alpha) ** 2 + (1.0 - rz) ** 2,
        (1.0 - sx) ** 2 + (4.0 + alpha + beta) ** 2 + rz * rz,
    )
    radius_sq = tuple((3.0 * math.sqrt(length) / 8.0 - 1.0) ** 2
                      for length in chord_sq)
    heights = (3.0, 3.0 + beta / 2.0, 3.0 - alpha / 2.0,
               3.0 + (beta - alpha) / 2.0)
    endpoint_gaps = tuple(section_worst_gap(centers, radius_sq, height, grid)[0]
                          for height in heights)
    print(f"endpoint boundary sample: best-of-four grid gap={min(endpoint_gaps):.12g}; "
          f"plane gaps={endpoint_gaps}")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Floating-point hypothesis scan for four chord disks at a limiting contact.

This is exploratory only. It does not certify a continuum of parameters or
points of the central square. The exact candidate inequalities and proof
status are described in CONTACT_DISKS.md.
"""

import math
import random


def disk_radius(diameter: float, height_offset: float) -> float:
    ball_radius = 3.0 * diameter / 8.0 - 1.0
    return math.sqrt(max(0.0, ball_radius * ball_radius - height_offset**2))


def main() -> None:
    rng = random.Random(20261204)
    trials = 12_000
    grid = [i / 20.0 for i in range(21)]
    feasible = 0
    worst_gap = (-math.inf, None)
    uncovered = None

    for _ in range(trials):
        c = rng.uniform(0.3, 0.7)
        d = rng.uniform(0.3, 0.7)
        alpha = rng.uniform(3.0 / 37.0, 1.0)
        beta = rng.uniform(3.0 / 37.0, 1.0)
        lam = c / alpha
        mu = d / beta
        if lam + mu > 4.0:
            continue

        # The two edge coordinates must lie in [0, 1].
        k_lo = max((1.0 - 1.0 / c) / beta, -(1.0 - d) / (alpha * d))
        k_hi = min(1.0 / beta, 1.0 / alpha)
        if k_lo > k_hi:
            continue
        k = rng.uniform(k_lo, k_hi)

        # Second-order necessary inequality for an interior limiting contact.
        balance = (
            lam
            + mu
            - 2.0 * k * (c * c + d * d)
            - 2.0 * k**3 * c * c * d * d
            + k * k * (lam * d * d + mu * c * c - 4.0 * (c * c + d * d))
        )
        if balance < 0.0:
            continue

        sx = c * (1.0 - beta * k)
        rz = 1.0 - d + alpha * k * d
        if not (0.0 <= sx <= 1.0 and 0.0 <= rz <= 1.0):
            continue

        total = alpha + beta
        diameters = (
            math.sqrt(16.0 + c * c + d * d),
            math.sqrt(sx * sx + (4.0 + beta) ** 2 + (1.0 - d) ** 2),
            math.sqrt((1.0 - c) ** 2 + (4.0 + alpha) ** 2 + (1.0 - rz) ** 2),
            math.sqrt((1.0 - sx) ** 2 + (4.0 + total) ** 2 + rz * rz),
        )
        offsets = (0.0, beta / 2.0, alpha / 2.0, abs(beta - alpha) / 2.0)
        centers = (
            (c / 2.0, 1.0 - d / 2.0),
            (sx / 2.0, (1.0 - d) / 2.0),
            ((1.0 + c) / 2.0, (1.0 + rz) / 2.0),
            ((1.0 + sx) / 2.0, rz / 2.0),
        )
        radii = tuple(disk_radius(D, h) for D, h in zip(diameters, offsets))

        # A grid point is uncovered if it lies outside every certified ball
        # section. Squared distances avoid unnecessary square roots here.
        local_worst = (-math.inf, None)
        for x in grid:
            for z in grid:
                gap = min(
                    (x - cx) ** 2 + (z - cz) ** 2 - radius**2
                    for (cx, cz), radius in zip(centers, radii)
                )
                if gap > local_worst[0]:
                    local_worst = (gap, (x, z))

        feasible += 1
        if local_worst[0] > worst_gap[0]:
            worst_gap = (
                local_worst[0],
                (c, d, alpha, beta, k, sx, rz, balance, local_worst[1]),
            )
        if local_worst[0] > 1e-9:
            uncovered = (local_worst[0], (c, d, alpha, beta, k, sx, rz, balance, local_worst[1]))
            break

    print(f"feasible samples: {feasible}; grid: {len(grid)}x{len(grid)}")
    print(f"worst max nearest-disk squared gap: {worst_gap[0]:.15g}")
    print(f"worst sample (c,d,alpha,beta,k,sx,rz,balance,point): {worst_gap[1]}")
    print(f"uncovered sample found: {uncovered is not None}")
    if uncovered is not None:
        print(f"first uncovered sample: {uncovered}")


if __name__ == "__main__":
    main()

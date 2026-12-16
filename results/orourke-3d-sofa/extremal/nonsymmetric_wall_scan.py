#!/usr/bin/env python3
"""Exact minimum of the nonsymmetric tube gauge on the lower wall of K4.

The topological step `compact_connected_body_has_k4_ordered_core_contacts`
places a point of a compact connected body on

    k4LowerWall = {x = 0} x [0,1] x [0,1].

The relaxed margin of nonsymmetric_bridge_scan.py is taken over the larger
region {x >= 0, y <= 1} and is therefore only a sufficient test. This script
computes the exact minimum of the gauge over the wall rectangle itself, for a
pose of the nonsymmetric family with base point (x0, 1, Z), and compares it
with the marker feasibility of the pose.

On the wall the gauge is, with X = -x0 > 0, u = 1 - y in [0,1] and
w = z - Z in [-Z, 1-Z],

    G = (sqrt2/s) * ( |d2*X - d1*w| + |k*d1*X + s^2*u + k*d2*w| ).

This is convex and piecewise linear, so its minimum over the rectangle is
attained at a vertex of one of the four sign regions. All such vertices are
pairwise intersections of the six lines

    u = 0, u = 1, w = -Z, w = 1-Z,
    d2*X - d1*w = 0,   k*d1*X + s^2*u + k*d2*w = 0.

Usage: python3 nonsymmetric_wall_scan.py
"""
import math

SQ2 = math.sqrt(2.0)


def params(k, phi):
    s = math.sqrt(1.0 - k * k)
    return s * math.cos(phi), s * math.sin(phi), k, 4.0 / k, s


def x0_of(d1, d2, D, s):
    return 1.0 - d1 * (D - 1.0) - d2 / (SQ2 * s)


def wall_gauge(d1, d2, k, s, X, Z, u, w):
    return (SQ2 / s) * (abs(d2 * X - d1 * w)
                        + abs(k * d1 * X + s * s * u + k * d2 * w))


def wall_min(d1, d2, k, s, X, Z, tol=1e-12):
    """Exact minimum of the gauge over {x=0} x [0,1] x [0,1]."""
    w_lo, w_hi = -Z, 1.0 - Z
    candidates = [(0.0, w_lo), (0.0, w_hi), (1.0, w_lo), (1.0, w_hi)]
    w1 = d2 * X / d1
    candidates += [(0.0, w1), (1.0, w1)]
    candidates += [(-(k * d1 * X + k * d2 * w_lo) / (s * s), w_lo),
                   (-(k * d1 * X + k * d2 * w_hi) / (s * s), w_hi)]
    candidates.append((-k * X / d1, w1))
    best = None
    best_point = None
    for (u, w) in candidates:
        if -tol <= u <= 1.0 + tol and w_lo - tol <= w <= w_hi + tol:
            value = wall_gauge(d1, d2, k, s, X, Z, u, w)
            if best is None or value < best:
                best = value
                best_point = (u, w)
    return best, best_point


def feasible_z_interval(d1, d2, D, s):
    """Z range forced by the three marked support points."""
    a = d1 / (SQ2 * s)
    c = d2 * D + a
    b = d2 * (D - 1.0) - a
    lo = max(-a, -b, 1.0 - c)
    hi = min(1.0 - a, 1.0 - b)
    return lo, hi


def upper_marker_x(d1, d2, s):
    return 1.0 + d1 - SQ2 * d2 / s


def scan_k(k, phis_deg, zs=41):
    print(f"== k = {k:.6f} ==")
    for phi_deg in phis_deg:
        phi = math.radians(phi_deg)
        d1, d2, k_, D, s = params(k, phi)
        X = -x0_of(d1, d2, D, s)
        lo, hi = feasible_z_interval(d1, d2, D, s)
        upx = upper_marker_x(d1, d2, s)
        x_ok = 0.0 <= upx <= 1.0
        if lo > hi or not x_ok:
            print(f"phi={phi_deg:6.2f}: infeasible pose "
                  f"(Z in [{lo:.5f},{hi:.5f}], upper marker x={upx:.5f})")
            continue
        worst = None
        worst_z = None
        for i in range(zs):
            Z = lo + (hi - lo) * i / (zs - 1)
            value, _ = wall_min(d1, d2, k_, s, X, Z)
            if worst is None or value < worst:
                worst = value
                worst_z = Z
        relaxed = SQ2 * s * X / max(d2, d1 / k_)
        print(f"phi={phi_deg:6.2f}: Z in [{lo:8.5f},{hi:8.5f}]  "
              f"relaxed margin {relaxed:8.5f}  wall min {worst:8.5f} "
              f"(at Z={worst_z:8.5f})  excluded={worst > 1.0}")
    print()


def main():
    for k in (7 / 8, 0.9):
        scan_k(k, [15, 18, 20, 22, 25, 30, 35, 40, 45, 50, 55, 60, 65, 70])
    print("== search for a feasible pose whose wall minimum is at most one ==")
    found = []
    for k in (0.8, 0.82, 0.84, 0.85, 0.86, 7 / 8, 0.88, 0.89, 0.9):
        for i in range(1, 400):
            phi = math.radians(i * 0.25)
            d1, d2, k_, D, s = params(k, phi)
            X = -x0_of(d1, d2, D, s)
            lo, hi = feasible_z_interval(d1, d2, D, s)
            upx = upper_marker_x(d1, d2, s)
            if lo > hi or not (0.0 <= upx <= 1.0) or X <= 0:
                continue
            for j in range(0, 41):
                Z = lo + (hi - lo) * j / 40
                value, point = wall_min(d1, d2, k_, s, X, Z)
                if value <= 1.0:
                    found.append((k, math.degrees(phi), Z, value, point))
    if not found:
        print("no feasible pose with wall minimum <= 1 in the scanned grid")
    else:
        print(f"{len(found)} grid hits; best few:")
        for row in sorted(found, key=lambda row: row[3])[:10]:
            k, phi_deg, Z, value, point = row
            print(f"  k={k:.4f} phi={phi_deg:7.3f} deg Z={Z:9.5f} "
                  f"wall min={value:8.5f} at (u,w)=({point[0]:.5f},{point[1]:.5f})")


if __name__ == "__main__":
    main()

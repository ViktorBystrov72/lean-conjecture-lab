#!/usr/bin/env python3
"""Exact hinge margin of the nonsymmetric bridge family.

The symmetric family of Stress.lean / BridgeConnected.lean has material axis
e = (d,k,d) with k^2+2d^2 = 1 and k*D = 4. Its lower-hinge estimate is the
L1-dual distance from the origin to a half-plane in the material coordinates
(h,g). This script checks the same computation for the nonsymmetric family

    e   = (d1, k, d2),   k^2 + d1^2 + d2^2 = 1,   s = sqrt(d1^2+d2^2),
    w_h = (d2, 0, -d1)/s,   w_g = (-k*d1, s, -k*d2)/s = e x w_h,

with the three marked support conditions of the five-point pose:

    lower  marker (station 0,   h=-1/sqrt2, g=0) at height y = 1,
    upper  marker (station D,   h=-1/sqrt2, g=0) at height y = 5,
    middle marker (station D-1, h=+1/sqrt2, g=0) at the outer wall x = 1.

The base point is P0 = (x0, 1, z0) with x0 = 1 - d1*(D-1) - d2/(sqrt2*s) and
free z0. The transported entrance square tube is {|h|+|g| <= 1/sqrt2}, whose
world gauge is G(P) = sqrt2*(|w_h.(P-P0)| + |w_g.(P-P0)|).

Claim checked here: for every point with x >= 0 and y <= 1 (any z)

    G(P) >= sqrt2 * s * (-x0) / max(d2, d1/k),

and the bound is attained at an explicit point with x = 0 and y = 1.

Usage: python3 nonsymmetric_bridge_scan.py
"""
import math
import random

SQ2 = math.sqrt(2.0)


def params(k, phi):
    s = math.sqrt(1.0 - k * k)
    return s * math.cos(phi), s * math.sin(phi), k, 4.0 / k, s


def frame(d1, d2, k, s):
    e = (d1, k, d2)
    wh = (d2 / s, 0.0, -d1 / s)
    wg = (-k * d1 / s, s, -k * d2 / s)
    return e, wh, wg


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def base_point(d1, d2, D, s, z0=0.0):
    x0 = 1.0 - d1 * (D - 1.0) - d2 / (SQ2 * s)
    return (x0, 1.0, z0), x0


def material_to_world(d1, d2, k, D, s, z0, station, h, g):
    e, wh, wg = frame(d1, d2, k, s)
    p0, _ = base_point(d1, d2, D, s, z0)
    return tuple(p0[i] + station * e[i] + h * wh[i] + g * wg[i] for i in range(3))


def gauge(d1, d2, k, D, s, z0, point):
    _, wh, wg = frame(d1, d2, k, s)
    p0, _ = base_point(d1, d2, D, s, z0)
    delta = tuple(point[i] - p0[i] for i in range(3))
    return SQ2 * (abs(dot(wh, delta)) + abs(dot(wg, delta)))


def margin_formula(d1, d2, k, D, s):
    _, x0 = base_point(d1, d2, D, s)
    return SQ2 * s * (-x0) / max(d2, d1 / k)


def minimizer(d1, d2, k, D, s, z0=0.0):
    """Explicit point with x = 0, y = 1 attaining the margin."""
    _, x0 = base_point(d1, d2, D, s)
    if d2 <= d1 / k:                      # regime B: max(d2, d1/k) = d1/k
        g = s * k * x0 / d1
        h = 0.0
        t = -s * g / k
    else:                                 # regime A: max(d2, d1/k) = d2
        h = -s * x0 / d2
        g = 0.0
        t = 0.0
    return material_to_world(d1, d2, k, D, s, z0, t, h, g)


def marker_conditions(d1, d2, k, D, s, z0):
    """Return (lower, upper, middle) markers and the feasibility of the pose."""
    low = material_to_world(d1, d2, k, D, s, z0, 0.0, -1.0 / SQ2, 0.0)
    up = material_to_world(d1, d2, k, D, s, z0, D, -1.0 / SQ2, 0.0)
    mid = material_to_world(d1, d2, k, D, s, z0, D - 1.0, 1.0 / SQ2, 0.0)
    feasible = (
        low[0] < 0.0 and 0.0 <= low[1] <= 1.0 and 0.0 <= low[2] <= 1.0
        and 0.0 <= up[0] <= 1.0 and 5.0 <= up[1] <= 6.0 and up[2] > 1.0
        and 0.0 <= mid[0] <= 1.0 and 0.0 <= mid[1] <= 6.0 and 0.0 <= mid[2] <= 1.0
    )
    return low, up, mid, feasible


def check_identity(k, phi, z0=0.0, trials=2000, seed=1):
    rng = random.Random(seed)
    d1, d2, k, D, s = params(k, phi)
    worst = 0.0
    for _ in range(trials):
        station = rng.uniform(-8.0, 8.0)
        h = rng.uniform(-1.0, 1.0)
        g = rng.uniform(-1.0, 1.0)
        point = material_to_world(d1, d2, k, D, s, z0, station, h, g)
        worst = max(worst, abs(gauge(d1, d2, k, D, s, z0, point)
                              - SQ2 * (abs(h) + abs(g))))
    return worst


def check_margin(k, phi, z0=0.0, trials=4000, seed=2):
    """Sample the region {x >= 0, y <= 1} and compare with the formula."""
    rng = random.Random(seed)
    d1, d2, k, D, s = params(k, phi)
    formula = margin_formula(d1, d2, k, D, s)
    star = minimizer(d1, d2, k, D, s, z0)
    at_star = gauge(d1, d2, k, D, s, z0, star)
    worst = 0.0
    for _ in range(trials):
        point = (rng.uniform(0.0, 3.0), rng.uniform(-6.0, 1.0), rng.uniform(-6.0, 6.0))
        value = gauge(d1, d2, k, D, s, z0, point)
        worst = max(worst, formula - value)
    return formula, at_star, worst, star


def symmetric_reduction(k, z0=None):
    """d1 = d2 = d must reproduce symmetricBridgeMaterialToWorld."""
    s = math.sqrt(1.0 - k * k)
    d = s / SQ2
    D = 4.0 / k
    if z0 is None:
        z0 = 0.5 - d
    worst = 0.0
    for station in (-1.0, 0.0, 2.5, D - 1.0, D):
        for h in (-1.0 / SQ2, 0.0, 1.0 / SQ2):
            for g in (-0.3, 0.0, 0.4):
                nonsym = material_to_world(d, d, k, D, s, z0, station, h, g)
                sym = (
                    -d * (D - 1) + d * station + SQ2 * h / 2 + 0.5 - k * SQ2 * g / 2,
                    1 + k * station + SQ2 * d * g,
                    1 - d + d * station - SQ2 * h / 2 - 0.5 - k * SQ2 * g / 2,
                )
                worst = max(worst, max(abs(nonsym[i] - sym[i]) for i in range(3)))
    return worst


def main():
    print("== identity and margin checks ==")
    for k, phi in ((7 / 8, math.pi / 4), (7 / 8, 0.9), (7 / 8, 1.2),
                   (0.9, math.pi / 4), (0.9, 1.0), (0.95, 0.7)):
        ident = check_identity(k, phi)
        formula, at_star, worst, star = check_margin(k, phi)
        print(f"k={k:.4f} phi={phi:.4f}: identity err {ident:.2e}; "
              f"margin {formula:.6f}, at minimizer {at_star:.6f}, "
              f"max violation {worst:.2e}, minimizer (x,y,z)="
              f"({star[0]:.6f},{star[1]:.6f},{star[2]:.6f})")
    print()
    print("== symmetric reduction (d1 = d2 = d, z0 = 1/2 - d) ==")
    for k in (7 / 8, 0.9, 0.95):
        print(f"k={k:.4f}: max coordinate difference {symmetric_reduction(k):.2e}")
    print()
    print("== margin profile at k = 7/8 ==")
    k = 7 / 8
    for phi_deg in (0, 5, 7, 10, 15, 18.9, 20, 25, 30, 35, 40, 45, 50,
                    54.65, 55, 58, 60, 61, 65, 70, 80, 89):
        phi = math.radians(phi_deg)
        d1, d2, k, D, s = params(k, phi)
        formula = margin_formula(d1, d2, k, D, s)
        _, _, _, feasible = marker_conditions(d1, d2, k, D, s, 0.0)
        print(f"phi={phi_deg:6.2f} deg  d1={d1:.5f} d2={d2:.5f}  "
              f"margin={formula:8.5f}  pose-feasible(z0=0)={feasible}")
    print()
    print("== is the margin maximal at the symmetric azimuth? ==")
    for k in (0.8, 7 / 8, 0.9, 0.95):
        phis = [1e-4 + (math.pi / 2 - 2e-4) * i / 4000 for i in range(4001)]
        margins = [margin_formula(*params(k, p)) for p in phis]
        best = max(range(len(margins)), key=lambda i: margins[i])
        sym = margin_formula(*params(k, math.pi / 4))
        print(f"k={k:.4f}: max margin {margins[best]:.6f} at phi="
              f"{math.degrees(phis[best]):.3f} deg; symmetric value {sym:.6f}")
    print()
    print("== critical azimuths at k = 7/8 (margin = 1) ==")
    k = 7 / 8
    s = math.sqrt(1 - k * k)
    lo, hi = 1e-6, math.atan(1.0 / k)
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if margin_formula(*params(k, mid)) < 1.0:
            lo = mid
        else:
            hi = mid
    phi_lo = 0.5 * (lo + hi)
    lo, hi = math.atan(1.0 / k), math.pi / 2 - 1e-9
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if margin_formula(*params(k, mid)) > 1.0:
            lo = mid
        else:
            hi = mid
    phi_hi = 0.5 * (lo + hi)
    print(f"phi_- = {math.degrees(phi_lo):.6f} deg, phi_+ = {math.degrees(phi_hi):.6f} deg")
    print(f"closed form phi_+: cos = k/(s*(4-k)) = "
          f"{k / (s * (4 - k)):.8f} -> "
          f"{math.degrees(math.acos(k / (s * (4 - k)))):.6f} deg")
    print()
    print("== z-feasibility of the minimizer inside the feasible azimuth band ==")
    for phi_deg in (20, 25, 30, 40, 45, 50, 54, 55, 58, 60):
        phi = math.radians(phi_deg)
        d1, d2, k, D, s = params(k, phi)
        low, up, mid, _ = marker_conditions(d1, d2, k, D, s, 0.0)
        lo_z = max(-low[2], -mid[2], 1.0 - up[2])
        hi_z = min(1.0 - low[2], 1.0 - mid[2])
        star = minimizer(d1, d2, k, D, s, 0.0)
        print(f"phi={phi_deg:5.1f}: z0 in [{lo_z:8.5f},{hi_z:8.5f}] "
              f"(empty={lo_z > hi_z}); minimizer z = {star[2]:8.5f}")


if __name__ == "__main__":
    main()

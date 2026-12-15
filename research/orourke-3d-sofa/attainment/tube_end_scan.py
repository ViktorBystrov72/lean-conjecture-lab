"""Numerical study of the tube-end relaxation of the distant sofa problem.

The relaxation is the one of TUBE_END.md. A compact body lies in a tube of
unit square section; the origin is a material point on one end face; the
orthonormal forms f, g, h satisfy

    f <= 1,  g <= 1,  -beta <= h <= 1-beta,  f >= 0 or g >= 0,

and both walls are touched, max f = max g = 1. In world coordinates the tube
axis is y, the section is (x, z) with -alpha <= x <= 1-alpha and 0 <= z <= 1,
and the half-tube is y >= 0. The body is the union of two arms with disjoint
interiors,

    P = {0 <= f <= 1, g <= 1},   Q = {f <= 0, 0 <= g <= 1}.

Arm volumes are floating-point estimates: the vertices of an arm are the feasible triple
intersections of its planes and the volume is the volume of their convex
hull. At depth zero a sample mean and a midpoint grid provide cross-checks.
For positive D the lower axial bound is -D instead of zero.

This script needs numpy and scipy. Run it from the repository root:

    python3 research/orourke-3d-sofa/attainment/tube_end_scan.py
"""

import itertools
import math

import numpy as np
from scipy.spatial import ConvexHull, QhullError

TARGET = 77.0 / 40.0
HALF = math.sqrt(33.0) - 1.0
E_X = np.array([1.0, 0.0, 0.0])
E_Y = np.array([0.0, 1.0, 0.0])
E_Z = np.array([0.0, 0.0, 1.0])


def frame_euler(gam, xi, psi):
    """A rotation with rows f, g, h; the second column is (f_y, g_y, h_y)."""
    cg, sg = math.cos(gam), math.sin(gam)
    cx, sx = math.cos(xi), math.sin(xi)
    cp, sp = math.cos(psi), math.sin(psi)
    return (np.array([[cg, -sg, 0.0], [sg, cg, 0.0], [0.0, 0.0, 1.0]])
            @ np.array([[1.0, 0.0, 0.0], [0.0, cx, -sx], [0.0, sx, cx]])
            @ np.array([[cp, 0.0, sp], [0.0, 1.0, 0.0], [-sp, 0.0, cp]]))


def arm_planes(alpha, beta, f, g, h, arm, D=0.0):
    """Half-spaces n.p <= c of one arm."""
    hs = [(E_X, 1.0 - alpha), (-E_X, alpha), (-E_Y, D), (E_Z, 1.0), (-E_Z, 0.0)]
    if arm == "P":
        hs += [(f, 1.0), (-f, 0.0), (g, 1.0)]
    else:
        hs += [(f, 0.0), (g, 1.0), (-g, 0.0)]
    hs += [(h, 1.0 - beta), (-h, beta)]
    return np.array([n for n, _ in hs], float), np.array([c for _, c in hs], float)


def polytope(A, b, eps=1e-9):
    """Numerical volume and vertices of {p : A p <= b}."""
    idx = list(itertools.combinations(range(len(b)), 3))
    M = np.array([A[list(t)] for t in idx])
    B = np.array([b[list(t)] for t in idx])
    good = np.abs(np.linalg.det(M)) > 1e-12
    M, B = M[good], B[good]
    if len(M) < 4:
        return 0.0, np.zeros((0, 3))
    V = np.linalg.solve(M, B[..., None])[..., 0]
    V = V[np.all(V @ A.T - b <= eps, axis=1)]
    if len(V) < 4:
        return 0.0, V
    V = np.unique(np.round(V, 9), axis=0)
    if len(V) < 4:
        return 0.0, V
    try:
        return float(ConvexHull(V).volume), V
    except QhullError:
        if np.linalg.matrix_rank(V - V[0]) == 3:
            raise
        return 0.0, V


def body(alpha, beta, f, g, h, D=0.0):
    total = 0.0
    mf = mg = -9.0
    V = []
    for arm in ("P", "Q"):
        A, b = arm_planes(alpha, beta, f, g, h, arm, D)
        vol, verts = polytope(A, b)
        total += vol
        if len(verts):
            V.append(verts)
            mf = max(mf, float((verts @ f).max()))
            mg = max(mg, float((verts @ g).max()))
    V = np.vstack(V) if V else np.zeros((0, 3))
    return total, mf, mg, V


def monte_carlo(alpha, beta, f, g, h, D=0.0, n=2000000, seed=17):
    rng = np.random.default_rng(seed)
    u = rng.uniform(-alpha, 1 - alpha, n)
    y = rng.uniform(-D, HALF, n)
    z = rng.uniform(0.0, 1.0, n)
    P = np.stack([u, y, z], axis=1)
    fv = P @ f
    gv = P @ g
    hv = P @ h
    keep = ((fv <= 1) & (gv <= 1) & (hv >= -beta) & (hv <= 1 - beta)
            & ((fv >= 0) | (gv >= 0)))
    return keep.mean() * (HALF + D)


def lattice(alpha, beta, f, g, h, D=0.0, k=200):
    grid = (np.arange(k) + 0.5) / k
    us = grid - alpha
    ys = grid * (HALF + D) - D
    zs = grid
    U, Y, Z = np.meshgrid(us, ys, zs, indexing="ij")
    P = np.stack([U.ravel(), Y.ravel(), Z.ravel()], axis=1)
    fv = P @ f
    gv = P @ g
    hv = P @ h
    keep = ((fv <= 1) & (gv <= 1) & (hv >= -beta) & (hv <= 1 - beta)
            & ((fv >= 0) | (gv >= 0)))
    return keep.mean() * (HALF + D)


def diagonal_configuration():
    """Same-sign example: f and g are the two diagonals of the section."""
    s = 1.0 / math.sqrt(2)
    return 0.5, 0.0, np.array([s, s, 0.0]), np.array([-s, s, 0.0]), np.array([0.0, 0.0, 1.0])


def opposite_configuration():
    """Opposite-sign candidate: f along the section, g and h in the plane."""
    alpha = 0.7043300631127845
    g = np.array([0.6487791548607624, 0.7609767461743797, 0.0])
    h = np.array([-0.760976746174372, 0.648779154860769, 0.0])
    f = np.array([0.0, 0.0, 1.0])
    return alpha, 0.0, f, g, h


def report(name, alpha, beta, f, g, h, D=0.0, checks=True):
    vol, mf, mg, V = body(alpha, beta, f, g, h, D)
    print("%-26s volume=%.12f  max f=%.9f  max g=%.9f  vertices=%d"
          % (name, vol, mf, mg, len(V)), flush=True)
    if checks:
        print("%-26s   monte carlo=%.9f   lattice=%.9f"
              % ("", monte_carlo(alpha, beta, f, g, h, D),
                 lattice(alpha, beta, f, g, h, D)), flush=True)
    return vol


def main():
    print("comparison value: 77/40 = %.9f" % TARGET)
    print("exact section area of the diagonal example: sqrt 2 - 1/4 = %.15f" % (math.sqrt(2) - 0.25))
    alpha, beta, f, g, h = diagonal_configuration()
    report("diagonal example", alpha, beta, f, g, h)
    for D in (0.4, 0.8):
        report("diagonal with D = %.1f" % D, alpha, beta, f, g, h, D=D, checks=False)
    alpha, beta, f, g, h = opposite_configuration()
    report("opposite-sign candidate", alpha, beta, f, g, h)


if __name__ == "__main__":
    main()

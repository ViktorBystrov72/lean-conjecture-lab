# Tied chain start and the L2 offset

Status: analysis note. The statements below combine STRESS.md and
AXIAL_DEFORMATION.md with the exact scalar lemmas already replayed in
`Stress.lean`. The two identities in the last two sections are analytic; they
are not yet formalized in Lean. No body, trace or passage statement is made.

## Setting

At the bridge pose a material point `(sigma,h,g)` has world coordinates

    x = baseX + d1*sigma + (d2/s)*h - (k*d1/s)*g
    y = 1 + k*sigma + s*g
    z = z0 + d2*sigma - (d1/s)*h - (k*d2/s)*g

with `s = sqrt(d1^2+d2^2)` and `k^2+d1^2+d2^2 = 1`. The L2 offset is
`X = -baseX`, the threshold is `T = max(d2, d1/k)/(sqrt 2 * s)`, and the L2
route needs `T < X`.

A single active first ordinary edge forces the chain start to the world lower
corner `x = 0`, `y = 1`; then
`nonsymmetric_corner_normal_first_point_no_margin` gives `X <= T`, so that
branch is closed. A tied first ordinary contact supplies no such world
incidence.

## Why the equilibrium data do not close the tied branch

The equilibrium identity (2) of STRESS.md splits, because the material field
`X` and the rotation field `Y` are independent, into

1. a vertex balance `sum_{c: a_c = p} mu(c) n_c = sum_{c: b_c = p} mu(c) n_c`,
   which contains weights and unit material normals `n_c = R_c^T e_{j_c}` and
   no material coordinate at all; and
2. the torque identity, in which the coordinates enter only through the chords
   `a_c - b_c`.

The tied-normal cone at the chain start `p` is therefore exactly the cone
condition `0 in conv{eps_c n_c}` of (1). Its generators are rotations, branch
labels and weights; it contains no station and no transverse coordinate.

A common material translation `(a_c,b_c) -> (a_c+t, b_c+t)` preserves every
chord `a_c - b_c`, hence every matrix `A_c`, every torque vector
`R_c(a_c-b_c) x e_{j_c}`, the mass split `mu(C_+)=4/5`, `mu(C_-)=1/5`, the
matrix obstruction and the cut estimate on `J = (U-sqrt 14, L+sqrt 14)`. The
equilibrium data consequently do not determine the absolute placement of a
contact point; they determine only world coordinate differences at a fixed
rotation.

Two further freedoms are specific to the tied branch. The corner normal
`-a e_x + b e_y`, `a,b >= 0`, is not one of the unit branch normals, so
`(a,b)` is free inside the cone, including the extreme rays `a = 0` and
`b = 0` where the ratio estimate `b/a < w_x/k < 3/4` of
AXIAL_DEFORMATION.md is undefined. And with `m >= 5` signed unit vectors in
general position the condition `0 in conv{eps_c n_c}` leaves a polytope of
weights of dimension at least `m-4`.

## The free variable that leaves X uncontrolled

In the normalization of `Stress.lean`, `baseX = 1 - d1*(D-1) - d2/(sqrt 2*s)`,
so

    X = d1*(D-1) + d2/(sqrt 2*s) - 1

depends only on the azimuth `(d1,d2)` and on the material span `D`. Note that
`X` is itself invariant under the material translation above, so that
invariance shows that positions are undetermined, not that `X` is free. What
leaves `X` free is that the equilibrium data constrain the azimuth only
through the cone condition (1) and through the torque identity, where the
azimuth appears on both sides. The remaining constraint is the corridor
feasibility of the body at the bridge pose, and the documented pose-level chain
conditions `7/9 <= k`, `k^2+d1^2+d2^2 = 1`, `k*D = 4` do not decide the sign
of `X - T`: the bridge pose `d1 = d2 = sqrt 30/16`, `k = 7/8`, `D = 32/7`
has `X - T = (25*sqrt 30 - 120)/112 > 0`, while
`nonsymmetric_chain_conditions_do_not_imply_corner_proximity` records a pose
with `X_0 - T = -1787/9843 < 0`.

## What the tied branch has to supply

For a material point at world height one, `k*sigma + s*g = 0`, and the exact
identity

    s^2 * (X + x) = d1*sigma + s*d2*h

holds, where `x` is the world abscissa of that point. Moreover every
entrance-square point at world height one satisfies

    (d1*sigma + s*d2*h)/s^2 <= T .

Therefore `T < X` is equivalent to

    x < (d1*sigma + s*d2*h)/s^2 - T <= 0 ,

so the chain start has to protrude into the strict lower wing by more than
`T - (d1*sigma + s*d2*h)/s^2 >= 0`. The single active branch supplies `x = 0`
and is therefore impossible; the tied branch supplies no positive lower bound
on the protrusion depth `-x`.

## A dichotomy from the local torque identity

If no ordinary contact occurs at the rotation of the opposite-wing contact, the
local torque identity of STRESS.md forces that contact to be vertical,
`x(q) = x(p)` and `z(q) = z(p)`. Its endpoints are then the two reflex
vertices `(0,1,1)` and `(0,5,1)`, so the chain start sits at the world lower
corner and the corner-normal obstruction applies to the tied branch as well.
The remaining case has ordinary contacts at that rotation: the transverse
offset `x(q)-x(p)+z(q)-z(p)` equals the weighted average of their torque
projections, which are `-Delta y` for an x-width branch, `Delta z + Delta x`
for a height branch and `-Delta x` for a z-width branch. That average has no
positive lower bound, so no material point with
`d1*sigma + (d2/s)*h - (k*d1/s)*g > 1 + T` follows, and no cost inequality for
a tied start follows either.

## Not asserted

No body, trace or passage statement is made here, and no abstract force datum is
identified with a realizable body. The two identities above are analytic;
`Stress.lean` contains the replayed scalar lemmas they use
(`nonsymmetric_corner_normal_transverse_bound`,
`nonsymmetric_corner_normal_first_point_no_margin`,
`nonsymmetric_lower_wall_gauge_exceeds_one`,
`nonsymmetric_chain_conditions_do_not_imply_corner_proximity`), not the
identities themselves.
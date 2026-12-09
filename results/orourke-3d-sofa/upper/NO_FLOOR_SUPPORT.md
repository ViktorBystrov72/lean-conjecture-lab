# Polar placement without a floor contact

**Research result, 5 December 2026.** A saved residual orientation box in the band
\(22/25\le k\le9/10\) still has a strict volume cap below \(58/25\) after
removing the assumed material contact at \(z=0\). The calculation uses only
the ordered lower x-wall contact and upper z-wall contact to bound its initial
placement. This closes that support gap for this one box; it is not a bound for
the full K4 passage or for all polar orientations.

## Two-contact placement interval

At the fixed low-polar pose, let the lower contact be
\(a=(0,y_a,z_a)\), with \(0\le y_a,z_a\le1\), and the upper contact be
\(b=(x_b,y_b,1)\), with \(0\le x_b\le1\) and \(5\le y_b\le6\). Let
\(v_a,v_b\in[-1/2,1/2]^2\) be their transverse material coordinates. With
crossing gradients \(g_{\tau,i}\), level gradients \(g_{\zeta,i}\), and
\(q=p/k\), the rigid-pose equations are

\[
\begin{aligned}
\tau+g_{\tau,0}v_{a,0}+g_{\tau,1}v_{a,1}&=y_a-1,\\
\tau+g_{\tau,0}v_{b,0}+g_{\tau,1}v_{b,1}&=y_b-1-(k/u)x_b,\\
\zeta+g_{\zeta,0}v_{b,0}+g_{\zeta,1}v_{b,1}&=1-q(y_b-3).
\end{aligned}
\]

They imply

\[
\begin{aligned}
4-k/u-r_\tau&\le\tau\le r_\tau,
&r_\tau&=(|g_{\tau,0}|+|g_{\tau,1}|)/2,\\
1-r_\zeta&\le\zeta\le1+r_\zeta,
&r_\zeta&=(|g_{\zeta,0}|+|g_{\zeta,1}|)/2+3|p/k|.
\end{aligned}
\]

The standard initial box intersects the upper-contact level interval with the
extra floor-contact interval, giving \(\zeta\le r_\zeta\). The no-floor
variant keeps the upper-contact interval \([1-r_\zeta,1+r_\zeta]\). The
theorem `polarCxxRigidPose_two_wall_contact_equations` derives the required
lower/upper contact equations from one affine low-polar rigid pose, and uses no
third material point. The
Lean theorem `polarCxxTwoWallContacts_bound_no_floor_translation` proves the
displayed real inequalities, and
`polarCxxAllPlacementsWithoutFloor_contains_from_two_wall_contacts` proves
that the directed integer endpoints contain every such translation. The
generic pruning theorem composes this initial box with the same support and
two-wall strip clips as the C++ verifier. The theorem
`no_floor_residual_caps_below_trial` checks both reported rational caps against
`58/25` exactly.

## Exact local replay

The residual box is the one encoded by `certify_polar_residual`:

\[
u\in[329667,329751]/10^6,\qquad
p\in[297500,297617]/10^6,
\]
with the vertical enclosure clipped to \(190000\le u^2+p^2\le225600\).
The checker uses the current two wall witnesses, the same absolute clear-volume
cap and the placed sphere section; only the upper endpoint of the initial
level interval changes. Two transverse meshes give:

| Mesh | Placement boxes | Clear-volume cap | Total-volume cap |
| ---: | ---: | ---: | ---: |
| 32 | 867 | \(2125546/10^6\) | \(2319929/10^6\) |
| 53 | 673 | \(2125546/10^6\) | \(2319955/10^6\) |
| 71 | 615 | \(2125546/10^6\) | \(2319853/10^6\) |

Both total caps are strictly below \(58/25=2320000/10^6\). The two meshes
are different discretizations of the same outward interval integrator, not
independent implementations.

Reproduce from the repository root:

```sh
c++ -std=c++17 -O3 -I results/orourke-3d-sofa/upper/poses \
  results/orourke-3d-sofa/upper/poses/no_floor_support/one_slab_gap.cpp \
  -o /tmp/sofa-no-floor-support
/tmp/sofa-no-floor-support --placed-polar-residual-mesh 53
/tmp/sofa-no-floor-support --placed-polar-residual-mesh 71
c++ -std=c++17 -O3 -I results/orourke-3d-sofa/upper/poses \
  results/orourke-3d-sofa/upper/poses/no_floor_support/one_slab_gap_mesh32.cpp \
  -o /tmp/sofa-no-floor-mesh32
/tmp/sofa-no-floor-mesh32 --placed-polar-residual-mesh 32
mkdir -p .lake/build/lib/lean
lake env lean -o .lake/build/lib/lean/ConnectedCore.olean results/orourke-3d-sofa/upper/ConnectedCore.lean
lake env lean -o .lake/build/lib/lean/WingAperture.olean results/orourke-3d-sofa/upper/WingAperture.lean
lake env lean -o .lake/build/lib/lean/ConnectedChordBridge.olean results/orourke-3d-sofa/upper/ConnectedChordBridge.lean
lake env lean -o .lake/build/lib/lean/NoFloorSupport.olean results/orourke-3d-sofa/upper/NoFloorSupport.lean
lake env lean results/orourke-3d-sofa/upper/FastInterval.lean
lake env lean results/orourke-3d-sofa/upper/ConnectedNoFloorSupport.lean
```

The no-floor verifier source SHA-256 is `774ade9f0f923d0aa41bd12fc83001e6d497d995afe1869fddb7f5023ba5fd5a`;
the reproduced residual binary SHA-256 is `e8ad2a4088704ea20602fecaa5d7d71cde3b494486b09278dfa2544e2b51e088`;
it differs from the main `one_slab_gap.cpp` only in the upper endpoint of
`all_placements.level`. The interval headers are the current source versions
recorded in [WING_APERTURE.md](WING_APERTURE.md). `NoFloorSupport.lean`
checks the two-contact placement inequalities and retention through the
placement pruning when its generated support and strip ranges enclose the true
contacts; its SHA-256 is `48c6ddd1e42af7373dfd848eb99de0463b17ef3b518cba95c70d48bf040a738e`.
The mesh-32 source SHA-256 is `1ad66396e1ea8733a07296211d8ea998502826e51eafe56e799f59ef5fa6466c`;
its full-band binary SHA-256 is `bd25425e446314ddece17926b34c481ed10f6fcb9d77b76e1d3fa0417ee0a22b`.
The finite placement enumeration and volume integration remain checked by the
C++ program.

## Faster exact fixed-point division

The profile placed most time in 128-bit quotient/remainder helpers inside the
sphere-section interval integration. The `fast/` source variant adds a guarded
path to `down` and `up`: if the wide numerator lies within signed 64-bit
bounds, it casts that same integer and performs the same truncating division
and remainder correction; otherwise it uses the original wide path. The
fallback preserves every case outside the fast guard. `FastInterval.lean`
proves that the negative-remainder correction is exactly floor division and
the positive-remainder correction exactly ceiling division for every positive
denominator. It also proves the `int64_t` conversion is the identity under the
runtime range guard; current SHA-256 is `0d7b5640f40ad37cdbd5391f28b93dbcab0b0efbd3fee14d9f7da9d2364a1628`.

The mesh-32 residual replay is unchanged: `2.319929`, 867 placement boxes,
with the same clear-volume cap `2.125546`. Its observed runtime fell from about
7.2 seconds to 2.4 seconds. This accelerates the finite computation but does
not change its mathematical scope.

```sh
c++ -std=c++17 -O3 \
  results/orourke-3d-sofa/upper/poses/no_floor_support/fast/one_slab_gap.cpp \
  -o /tmp/sofa-no-floor-fast
/tmp/sofa-no-floor-fast --placed-polar-residual-mesh 32
lake env lean results/orourke-3d-sofa/upper/FastInterval.lean
/tmp/sofa-no-floor-fast --low-polar --wing-volume --next-polar-band
```

The fast interval header SHA-256 is `a5c8ff66e3f15f26edd6399b17abdf47f1a2ed46376efcc4b9bc4d88256e98`;
the full-band binary SHA-256 is `79cd25404e5fe166b81d601cf60058cd8c50dd04eaf0b6e717285b927caf4e4b`. At 23:51 (+0500), fast primary PID `10669` had covered 3,840 tilt boxes / 901,395 placement boxes. Fast alternate PID `77327` was at 2,816 / 634,615. Logs are `sofa-polar-band-no-floor-fast-20261205-primary.log` and `sofa-polar-band-no-floor-fast-20261205-alternate.log` in BB thread storage.

The slower full-band runs remain active for comparison: the base no-floor PID `33637` is at 1,792 / 304,667 and mesh-32 PID `73041` at 2,048 / 389,559 at the same poll. None of the four has a terminal certificate.

`ConnectedNoFloorSupport.lean` composes this with the actual compact connected
K4 contact theorem. Under its stated low-polar pose and frame-enclosure
hypotheses, it returns the connected-core lower/upper contacts, their
`WallRanges` certificate, and the no-floor initial placement box for that same
pair. It does not assume a third body point at `z=0`. Its SHA-256 is
`0a4b6f9704ecbecb850ff04d92627bf10e7fba1306703f3bcf859a2ff52946fc`.

The first live checkpoint at 22:45 (+0500) recorded the base no-floor replay
at 768 tilt boxes / 115,661 placements and the mesh-32 replay before its first
progress line. This is historical and superseded by the live counts above.

## Remaining scope

This result removes the third-support premise from one orientation box only.
The full band still needs a complete no-floor replay, and the global K4 proof
still needs the passage-level orientation and event hypotheses on every
trajectory. The established interval remains
\(33074844023/17179869184\le V^*(K_4)\le2329/1000\); neither the exact
supremum nor attainment is determined here.

## Fast sphere-distance precheck

In `Integrator::missing_sphere_section`, the repeated interval distance
calculation is now preceded by a conservative empty-section test. For an
offset rectangle, let `nearest_x` and `nearest_z` be its minimum absolute
scaled coordinates. Every point `(x,z)` in the rectangle satisfies
`nearest_x/10^6 <= |x|` and `nearest_z/10^6 <= |z|`. The stored
`vertical_squared_lower` is the lower endpoint of `square(frame.vertical)`.
Directed integer rounding therefore gives lower bounds for
`k^2*(x^2+z^2)` and an upper bound for the scaled sphere radius squared. If
`radius_sq_upper <= perpendicular_sq_lower`, then the sphere radius squared
is no larger than `k^2*(x^2+z^2)`; adding the nonnegative square of the axial
coordinate cannot make the point lie inside the sphere. Returning an empty
section is sound for every point of the offset rectangle.

`FastSphereSkip.lean` proves this metric implication and connects the C++
branch condition to the outward `down`/`up` arithmetic, interval square lower
bound, and `min_abs` enclosure. It replays with `lake env lean
results/orourke-3d-sofa/upper/FastSphereSkip.lean` (exit 0, no warnings),
source SHA-256 `f4ce8d66ceb6b560e83a4d7f90036da1db70f976b8510a648b1e4433fd0f27b8`.
The C++ diff against the fast-division source contains only the cached square
lower endpoint and this early return. The fast-skip source SHA-256 is
`463bbe65642f172d5287034b621e5ea1e2ed8eb43a1b5ad284c18b73e258f5d7`; the
binary SHA-256 is
`df78a2ca6f889c68c8c41eff1f0f38fdd23a3effedd9bcca5fe6489c13744a8e`.

The residual mesh-32 replay remains exactly unchanged: clear-volume cap
`2125546/1000000`, 867 placements, total cap `2319929/1000000` (2.30 seconds).
This verifies that the optimization preserves the previous outward cap on
that residual box; it is not a new global K4 estimate. A distinct
`--alternate` full-band run is active as PID `2640` (BB exec session `69274`),
with its command and progress log in BB thread storage as
`sofa-polar-band-no-floor-fast-skip-alternate-20261206.log`. Its first
checkpoint was 256 polar tilts / 28,180 placement boxes; at 00:21 (+0500) it
had advanced to 768 / 126,300. No terminal certificate has appeared. The four
earlier base, mesh-32, fast, and fast-alternate full-band runs also remain
active.

Reproduce the local result and Lean checks from the repository root:

```sh
c++ -std=c++17 -O3 -I results/orourke-3d-sofa/upper/poses \
  results/orourke-3d-sofa/upper/poses/no_floor_support/fast_skip/one_slab_gap.cpp \
  -o /tmp/sofa-no-floor-fast-skip
/tmp/sofa-no-floor-fast-skip --placed-polar-residual-mesh 32
lake env lean results/orourke-3d-sofa/upper/FastInterval.lean
lake env lean results/orourke-3d-sofa/upper/FastSphereSkip.lean
```

The proven global interval remains
`33074844023/17179869184 <= V*(K4) <= 2329/1000`. Even completion of this
polar-band cover would only address one conditional orientation band; the
global passage hypotheses and a matching sharp lower construction remain
open.

At 02:39 (+0500) on 6 December the five live full-band runs were at these
tilt/placement counts: base `33637` 3,328/646,562; mesh-32 `73041`
4,352/1,296,532; fast primary `10669` 7,424/4,150,027; fast alternate `77327`
6,400/3,738,684; fast-skip alternate `2640` 5,888/3,283,687. None had a
terminal certificate.

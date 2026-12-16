# Where the three-dimensional sofa work stands

## Published lines of work before this continuation

The branch names below refer to [ViktorBystrov72/math](https://github.com/ViktorBystrov72/math)
in the snapshot preceding this update on 16 December 2026. The snapshot of [main](https://github.com/ViktorBystrov72/math/tree/e21b29198891f879234659aae904a12e63660175)
already includes the distant-turn and attainment work. The early
short-gap calculations live on a separate line.

| Line | Last research revision | What it established or left open |
| --- | --- | --- |
| [research/orourke-3d-sofa](https://github.com/ViktorBystrov72/math/tree/research/orourke-3d-sofa) | [759516e](https://github.com/ViktorBystrov72/math/tree/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa) | At the experimental gap four, $1.925209\ldots\le V(4)\le2.329$ and $W(4)\le2.33$. The ordinary supremum stabilizes by $5.67$. A [tied first contact](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/extremal/TIED_ENDPOINT.md) left the bridge offset unresolved by the force data alone. |
| `research/orourke-distant-turns` | [9ac952a](https://github.com/ViktorBystrov72/math/tree/9ac952aab105fc7ba3eb13bc314918434ffe6ed5/results/orourke-3d-sofa) · [PR #8](https://github.com/ViktorBystrov72/math/pull/8) | At $M\ge6$ a computable series determines the ordinary supremum $V$. A single compact connected body of volume $V$ has a connected trace of legal poses. Every strict contraction has a continuous passage. |
| `research/orourke-attainment` | [64fc5d5](https://github.com/ViktorBystrov72/math/tree/64fc5d54f83e6cfe60a54d4d3aa1be8afa67a647/research/orourke-3d-sofa/attainment) · [PR #41](https://github.com/ViktorBystrov72/math/pull/41) | The [lower bound](../../research/orourke-3d-sofa/attainment/BOLT_EXTENSION.md) improves to $1.929463\ldots$ using Bolt’s construction. The upper bound on main was $2.25$. The local analysis treats irregular components of a turn and accumulating switches between turns. Neither obstruction was ruled out in general. |

Only the first of these three research branches was still a published
branch head in the snapshot. The other live heads were `main` and
`research/collatz-metal-workers`. The latter has no separate continuation
of the sofa problem. The local name `research/orourke-3d-sofa-strip-soundness`
points at [2d90a71](https://github.com/ViktorBystrov72/math/tree/2d90a71),
before the sofa results. The paper in this directory describes the
six-unit theorem at the time of the distant-turn work.

## Results in this continuation

The [problem statement](SOURCES.md) fixes the corridor convention and
free endpoint orientations. A relaxation replaces a continuous passage
by a compact connected set of legal poses meeting the two end conditions.
For each $M>0$ write $O(M)$ for the supremum with clearance, $V(M)$ for
the ordinary supremum, $W(M)$ for the relaxed maximum and $V$ for the
distant value.

* **How far apart?** The [transfer proof](upper/REMOTE_SEPARATION.md#at-the-diameter-endpoint)
  includes $M=\sqrt{33}$ for every passing body, even at repeated
  switches. An [integer cover](upper/REMOTE_SEPARATION.md) shows that
  for $M\ge16/3$ the ordinary volume set is independent of $M$, as is
  the relaxed set. This sharper threshold uses the diameter exclusion
  only for volumes at least $481/250$.
* **Is the diameter estimate sharp?** The [bent bar with two solid attachments](upper/REMOTE_DIAMETER.md)
  passes at every $M\ge\sqrt{33}-2$ and attains the maximum diameter
  $\sqrt{33}$ with positive volume. At each such length and each
  prescribed coordinate allowance $0\le r<1/2$, the maximum is
  $(1-2r)\sqrt{33}$. This remains true at any prescribed volume
  between zero and $(1-2r)^3\pi/1536$. The construction and bounds
  are checked in Lean. [Rigidity at equality](upper/REMOTE_PINCH.md)
  forces unique tips and a single cut point in their bisector.
  Bodies with connected dense interior approach the same diameter
  at any fixed volume $0<v<\pi/1536$ but never reach it.
* **How large?** The [parallel section comparison](upper/REMOTE_EXPOSURE.md)
  gives $1.929463<V\le219/100$ with the published lower construction.
  [Two partial turns](upper/NEARBY.md) give $W(M)\le23/10$ for
  $M\ge3$. Thus at four we have $V\le O(4)\le V(4)\le W(4)\le2.30$.
* **Which lengths can be exceptional?** The [limit theorem](upper/REMOTE_LIMITS.md)
  gives $O(M)=V(M+)$ and $W(M)=V(M-)$ for all $M>0$.
  These differ at most countably often. There is a relaxed maximizer
  at each length. The volume set with clearance is $[0,O(M))$.
  A [critical gap](upper/REMOTE_FRONTIER.md) at fixed $v/(M+1)^3$
  gives the common boundary and the largest translation allowance as
  a supremum. A [finite grid](upper/REMOTE_ENCLOSURES.md) computes
  the inverse with a certified error, without assuming the two limits
  agree.
  A [ball comparison](upper/REMOTE_BALL.md) proves
  $O(M)^{1/3}\ge wW(L)^{1/3}+(1-w)(\pi/6)^{1/3}$ for $0<M<L$,
  where $w=(M+1)/(L+1)$. It gives a Lipschitz estimate for the
  normalized inverse. The Lean proof includes Brunn–Minkowski for
  nonempty compact subsets of three-space and the planar midpoint
  inequality.
* **Which volumes occur?** At every $M>0$ the [relaxed volume set](upper/REMOTE_VOLUME_SETS.md)
  is exactly $[0,W(M)]$. The ordinary set is $[0,V(M))$ or $[0,V(M)]$.
  Any compact connected body has representatives of every smaller
  volume down to zero with exactly the same poses at all positive
  lengths. A prescribed closed subset can be retained up to its
  own volume. [Finite unions of cubes](upper/REMOTE_SOLID.md)
  with connected dense interior and positive allowance give exactly
  $(0,O(M))$. For a [fixed trace or an exact pose class](upper/REMOTE_VOLUME_SETS.md#fixed-traces-and-exact-pose-classes)
  the largest volume exists whenever the indicated family is nonempty
  and has a relaxed passage.
* **What information determines a maximizer?** Its [boundary](upper/REMOTE_SHELL.md)
  is compact and connected, has zero volume and preserves every pose.
  [Ten directional views](upper/REMOTE_FACES.md) recover the whole
  maximizer and six recover its volume. Under the weaker saturation
  hypothesis 26 views suffice. Every exterior point has an escape to
  infinity with at most one bend. The [stability estimates](upper/REMOTE_STABILITY.md)
  control changes of volume and boundary under perturbations. A written
  area argument for distant maximizers gives
  $6(\pi/6)^{1/3} V^{2/3}\le\mathcal H^2(\partial B)\le6V\le13.14$.
* **What are the first coefficients?** [Integer sections](upper/REMOTE_THIRD.md)
  give $A_3=120$ and $245\le A_4\le248$, so $104\le 8A_2-A_4\le107$.
  [Refinement by arbitrary factors](upper/REMOTE_MULTIPLES.md) gives
  $A_{kn}\le k^3A_n$ and the same inequality for $B_n(M)$.
  Taking three as the first factor removes $42/27$ from the initial
  upper sum of six.
* **How expensive are approximate motions?** The [walk estimate](upper/REMOTE_BUDGET.md)
  gives a single sequence for the outer covers of any relaxed distant
  maximizer. Rotation length divided by $n^2$ and transfer count divided
  by $n^{3/2}$ are summable on dyadic scales, even after taking the
  worst level in each dyadic range. Bounded transfers remain open.
* **Can finite tests see time?** The [time tables](upper/REMOTE_TIMED.md)
  test exact ordinary volume at every rational gap. A single sequence
  of integer slopes must work across all dyadic resolutions. At six
  the target at level $n$ is $A_n/(n+4)^3$ and the translation box
  has radius 21. The [series for a fixed schedule](upper/REMOTE_TIMED.md#the-maximum-under-fixed-bounds)
  has decreasing upper estimates and attains its limit whenever
  a passage under that schedule is possible. The [line algorithm](upper/REMOTE_TIMED.md#intersecting-line-sections)
  checks one table in $O(n^3)$ arithmetic operations.
* **When does a trace give a motion?** The [interior criterion](upper/REMOTE_INTERIOR.md)
  gives full-size passage if the endpoint orientations lie in a
  connected subset of the interior of feasible orientations. The
  motion may change the route. The [old counterexample](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/extremal/POSE_LIFT.md)
  concerns a prescribed arc.
* **What happened to the four contacts?** The [middle-square argument](upper/REMOTE_CONTACT_SQUARE.md)
  eliminates the central range at four for all shears subject to
  the first-order balance, including the [sample missed by four earlier balls](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/extremal/CONTACT_DISKS.md).
  No such four marks in the indicated unit squares are possible for
  $M>\sqrt{17}$. The [tied-contact argument](upper/REMOTE_TIED_ENDPOINT.md)
  separately proves $X\le T$ for every connected crossing of the lower
  gate in the specified tube. The crossing point need not carry the
  force. The $z$ branch contributes $-\Delta y$ to the projected
  torque. These results do not classify all equilibrium measures.
* **What about an isolated moving slab?** Under the local hypotheses
  in the [two-scale cut](../../research/orourke-3d-sofa/attainment/SLAB_GROWTH.md),
  [the critical growth estimate](../../research/orourke-3d-sofa/attainment/SLAB_ENVELOPE.md)
  forces a lower bound $cR^{(5\sqrt{17}-19)/8}/(\log R)^d$ along
  arbitrarily large radii unless the two limiting curves split onto
  the axes. It also controls mean square oscillation on growing intervals.

## Open questions

The numerical results above use completed runs. The [fourth grid](upper/REMOTE_THIRD.md#unfinished-search-for-the-exact-fourth-coefficient)
has a candidate optimum of 245. A separate attempt at $W(M)\le2.28$
for $M\ge3$ still lacks a complete cover near the bisectors. The
verified bound for this range is $2.30$.

1. Does a full-size maximizer admit a continuous passage at six?
   The question is the same throughout $M\ge16/3$. The [attainment
   notes](../../research/orourke-3d-sofa/attainment/) give hypotheses
   under which particular obstructions can be excluded.
2. Is $V(4)=V$? Do $O(4)$ and $W(4)$ agree? Counting the exceptional
   lengths alone says nothing about this particular length.
3. What is the least stabilization threshold? Equality of suprema,
   equality of volume sets and equality of the classes of passing bodies
   are separate assertions.

## Reproduction

Run from the repository root after installing the pinned Lean toolchain
and fetching the Mathlib cache.

```sh
r=results/orourke-3d-sofa
python3 -B "$r/verify.py" --all-checkers
python3 -B "$r/upper/verify_exposure.py"
python3 -B research/orourke-3d-sofa/attainment/verify.py
python3 -B "$r/upper/poses/remote_gap.py"
python3 -B "$r/upper/poses/remote_timed.py"
python3 -B -m unittest discover -s "$r/upper/poses" -p 'test_remote_*.py'
```

The first command checks the original series and related results.
The second checks the supporting geometry, the transfer including
equality at $\sqrt{33}$, the limits, the finite enclosures, the
volume intervals, boundary reconstruction, the time tables and the
sharp diameter, rigidity, solid approximation, clearance examples and
lemmas on interpolation and grid distances.
The third checks auxiliary lemmas used in the attainment research.
See [the numerical proof guide](README.md#numerical-bounds) for the
separate full computations behind $219/100$, $23/10$, $16/3$ and the
rational lower construction. The [third and fourth grids](upper/REMOTE_THIRD.md#reproduction)
have their own reproduction commands. Those computations and the external
gap-four passage used for the stronger lower bound lie outside
the Lean exports.

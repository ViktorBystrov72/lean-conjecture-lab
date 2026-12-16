# Attainment in the distant three-dimensional sofa problem

**Attainment remains open.** The [series theorem](../../../results/orourke-3d-sofa/)
determines the supremum $V$ for $M\ge6$. It is still unknown whether
some compact connected body of volume $V$ can pass both turns at full
scale by a continuous rigid motion. These research notes give partial
results toward that question.

The [diameter and transfer argument](../../../results/orourke-3d-sofa/upper/REMOTE_SEPARATION.md)
identifies the same supremum and the same full-size attainment question
for every $M\ge16/3$. It works for both ordinary and relaxed passages.
The local analyses below still use the distant model at six, with the
hypotheses specified in each note.

For all $M>0$ the [one-sided limits](../../../results/orourke-3d-sofa/upper/REMOTE_LIMITS.md)
identify the relaxed maximum and the supremum with clearance. At six
both values equal $V$. The [interior criterion](../../../results/orourke-3d-sofa/upper/REMOTE_INTERIOR.md)
constructs paths when a joining continuum of feasible orientations
lies in the relative interior in $SO(3)$. The [critical-length theorem](../../../results/orourke-3d-sofa/upper/REMOTE_FRONTIER.md)
also identifies ordinary attainment at six with attainment of the
largest admissible translation error for a range of volumes at four.
The [research history](../../../results/orourke-3d-sofa/PROGRESS.md)
links these results to the earlier short-gap investigations.

## Reading guide

| Question | Starting point | Scope |
| --- | --- | --- |
| How large a body can we exhibit? | [Lengthening a passage](BOLT_EXTENSION.md) | The published gap-four example gives $V>1.929463$ at distant turns. |
| What can prevent a continuous passage? | [Local geometry](LOCAL_GEOMETRY.md) and [transfer counts](BRANCH_BUDGET.md) | A connected set of poses need not supply paths inside each turn or finitely many transfers between them. |
| Can we test attainment directly? | [Finite time tables](../../../results/orourke-3d-sofa/upper/REMOTE_TIMED.md) | At six one schedule must pass the tests for $A_n/(n+4)^3$ at every dyadic resolution. |
| Can we change the volume without changing pose data? | [Exact volume sets](../../../results/orourke-3d-sofa/upper/REMOTE_VOLUME_SETS.md) | Every volume down to zero occurs with all poses preserved. A fixed admissible pose class has a maximum. |
| Does the boundary carry enough information? | [Boundary reconstruction](../../../results/orourke-3d-sofa/upper/REMOTE_SHELL.md) | For a maximizing body the boundary is connected, passes exactly the same pose tests and determines the body. |
| What restrictions apply in every direction? | [Chord midpoints](CHORD_BALL.md), [forbidden intervals](CHORD_PROFILE.md) and [long sections](LONG_SECTIONS.md) | These bounds already apply to connected marked traces. |
| What is known at a maximizer? | [Contact forces](FORCES.md), [repeated switches](#repeated-switches) and [moving slabs](#a-single-moving-slab) | The local exclusions have additional hypotheses. The general cases remain open. |

The [verification guide](#verification) lists the individual lemmas
checked in Lean. The geometric arguments are written proofs. Notes
that use finite computations give their own programs and reproduction
instructions. The [numerical examples](SIDE_DEPTH_NUMERIC.md) are
exploratory.

## Question and starting point

Use [O'Rourke's question](https://mathoverflow.net/questions/246914)
and the [corridor convention](../../../results/orourke-3d-sofa/SOURCES.md)
of this repository. The body must be compact and connected. At every
time it is moved by a proper rotation and a translation, continuously
in time. The whole body starts in the entry arm and finishes in the
exit arm. For the clear middle length $M\ge6$ the
[series theorem](../../../ConjectureLab/Orourke/Distant.lean)
identifies the ordinary supremum $V$. The
[limit argument](../../../results/orourke-3d-sofa/upper/REMOTE_LIMIT.md)
gives a maximizer of volume $V$ for a compact connected set of
poses. Every strict contraction has a continuous passage.
The question concerns the full volume and a single continuous
passage, including both endpoints. The choice of maximizer is free.

One can use the same two
[rotation labels](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md)
for all these lengths. In rotated coordinates the lower label $A$
requires a full unit slab in $z$ and the gate
$x_r-x_b\le1$ or $y_b-y_s\le1$ for every material triple.
The upper label $D$ requires a full slab in $x$ and the gate
$z_b-z_s\le1$ or $y_r-y_b\le1$. A switch has both full widths.
A finite chain of paths in the labels, from an entrance mark
to an exit mark, gives a continuous passage by translation
along the middle arm at switches and slides at the ends.
A connected rotation trace is enough for the relaxed problem.
The distinction is also expressed by the
[finite witness criterion](../../../results/orourke-3d-sofa/upper/REMOTE_ATTAINMENT.md).

## What would have to fail

[Local geometry](LOCAL_GEOMETRY.md) separates two possible
obstructions. Call a label regular here when each component is
path connected and there are only finitely many components above
any fixed positive diameter.

1. A label could be irregular. Then a nondegenerate continuum
   is approached by separate connected sets. The
   [clause calculation](EDGE_BALANCE.md) reduces the number of
   simultaneous contact conditions and tracks ties at an inner edge.
   The [slab results](#a-single-moving-slab) address some of the
   resulting configurations.
2. Even for regular labels, switches of opposite reachability
   could accumulate at a switch. [Both boundaries](SWITCH_BOUNDARY.md)
   and [local completion](TRANSFER_LIFT.md) give necessary conditions
   on the same limiting switch. The
   [switch results](#repeated-switches) exclude further cases.

It would suffice to rule out both obstructions for one relaxed
maximizer. [Restriction to a marked component](COMPONENT_TRACE.md)
puts the obstructions on an actual maximizing trace. When the
angular conditions there hold, the first obstruction yields
separated continua of slab normals and one can make the planar
gates strict over a smaller patch.

[The transfer count](BRANCH_BUDGET.md) has an exact limit on each
dyadic branch. It counts the least number of changes needed to join
the marks by a finite chain of **connected** sets, allowing infinity.
Even minimizing separately over the near-maximizers at each level
gives a limit, the minimum of this count over all relaxed maximizers.
The [two-label test](TUNNEL_PHASE.md) and the [level-two example](TWO_TURNS.md)
illustrate the finite calculation. To get paths, the
[block criterion](../../../results/orourke-3d-sofa/upper/REMOTE_ATTAINMENT.md)
also controls oscillations within each label. A uniform
[rotation length bound](ROTATION_BUDGET.md) together with bounded
transfers suffices.

[Summable normalized costs](../../../results/orourke-3d-sofa/upper/REMOTE_BUDGET.md)
hold for the outer covers of any relaxed maximizer. The same walks
have $L=o(n^2)$ and $T=o(n^{3/2})$. The argument interpolates between
switch rotations at a coarser angular scale than the individual labels.
These estimates still allow both quantities to diverge.

[Lengthening Bolt's passage](BOLT_EXTENSION.md) gives
$V>1.929463$ at every distant length. It uses the free-end example
at gap four and an independent check of the material bounds. This
separates the specific double-screw union of volume $1.9254401\ldots$
from a maximizer. The original local exclusions below still use
their weaker numerical premise.

## Volume and contacts

[Variation of the material and the rotations](PRESSURE.md)
gives a balance of at most four branches at a single pose.
Using $V>77/40$ from the [separate numerical certificate](../../../results/orourke-3d-sofa/variational/DOUBLE_SCREW.md)
also gives a contact inside the convex hull. The functional
inequality itself needs no numerical lower bound.
[Common pressure](FORCES.md) constructs one distribution on
balanced packets for all smooth test fields. It gives a perimeter
bound and identifies contacts near every essential boundary point.
The individual weights in a limiting packet can vanish.

[Two cubes](TWO_CUBES.md) excludes **opposite inward wall normals**
at the same material point on any maximizing trace, even from
different poses. Two opposite inner branches would cover almost
all the material by two unit cubes with one common axis. A
diagonal pose of that axis forces volume at most $77/40$.
[Estimating both losses](CUBE_OCCUPANCY.md) bounds the volume
inside these cubes by $1.914$ even when some material lies outside.
This yields a [uniform angular gap](CONTACT_ANGLE.md) with
$|f_1+f_2|>1/1550$ for any two active inward unit normals at
one point. The [scalar check](cube_occupancy_check.py) verifies
the constants. Positive dependences among more normals remain possible
in these estimates.
[Inward directions on a line](LINE_DIRECTIONS.md) uses a choice
of inclusion-minimal material to rule out a positive dependence
among the branches constant on a switch contact line when
its hypotheses hold.

[The tube intersection estimate](TUBE_AXES.md) gives a common
orientation of all enclosing tube axes with pairwise angle sine
at most $1/V$. Both turns require an interval of signed ratios
for each such axis. At a diagonal, each arm has more than $.515$
volume outside the other. [The scalar inequalities](TubeAxes.lean)
include the squared density estimate for a square projection.

[The length test](SHORT_TUBE.md) shows that in every enclosing
unit square tube a relaxed maximizer has axial span greater than
$2.1$. At a switch this leaves more than $0.1$ between the
two height thresholds. The proof uses one diagonal pose of a
connected trace and a lower bound of $1.929$ on the volume.

[Affine roofs](ROOF.md) also exclude short tubes cut off by
an inclined plane. The [rational check](roof_check.py) covers
thirteen ranges of slopes. A second estimate combines the length
of the material on each axial line with the length of an interval
containing that part of the material. The two lengths can differ
when a gate removes an open interval.

[Using both diagonal poses](BOX_LOSS.md) gives bounds inside
**every** oriented rectangular box with sides $1,1,m$. At
$m=2,2.04,2.10,2.15,2.20$ the upper bounds on the volume inside
are $1.790,1.820,1.858,1.895,1.928$, respectively. In particular
the span in any enclosing square tube exceeds $2.2$ at a relaxed
maximum. The proof does not need a finite number of transfers.
It includes [exact scalar comparisons](box_loss_check.py) and
[Lean checks of the separation arguments](BoxLoss.lean).

[Parallel sections](FIBER_TAIL.md) have total length at most three
on each line in any direction. At a fixed direction, the integral
of the excess over $2.84$ is at most $.0117$ on the perpendicular
plane. The bound follows by integrating a diagonal elbow with a
sliding slab window. A [rational check](fiber_tail_check.py)
covers six cutoffs and [Lean](FiberTail.lean) checks the scalar
identities.

[Chord midpoints](CHORD_BALL.md) give forbidden open balls for
every chord of the convex hull longer than three. The proof uses
a crossing for each prescribed material point. It also gives a
decreasing bound on occupied length as the hull section grows
beyond three. [Lean](ChordBall.lean) checks the closed cover and
the scalar inequalities.

[The full chord profile](CHORD_PROFILE.md) bounds the occupied
length in a hull interval of length $L>3$ by
$L(1-\sqrt{(L-3)/(L+1)})$. When one endpoint is material it also
gives forbidden balls away from the midpoint. [Lean](ChordProfile.lean)
checks the algebraic steps.

[Long sections](LONG_SECTIONS.md) combine the inverse chord bound
with the diagonal pose. In every direction the integrated excess
of occupied length over $2.575$ is at most $.0617$, and over $2.84$
at most $.001821$. The [integer calculation](long_sections_check.py)
covers the pitch interval and compares the formula against exact
polygon projections. [Lean](LongSections.lean) checks the scalar
reductions.

[The end of a tube](TUBE_END.md) cannot meet a tied inner gate of any
normalized pose. The fiber bound for such a coincidence is $\sqrt3$,
strictly below the volume of a relaxed maximizer. This works for
any enclosing unit square tube. With another material point on the
same axial line, [the shifted estimate](SIDE_DEPTH.md) requires a tie
to be more than $2/5$ from the end opposite that point.
[Contact mass at the ends](END_PRESSURE.md)
uses minimal material while keeping the original supports. It gives
one packet law controlling individual endpoint weights in thin boxes
near either end.

## Repeated switches

**Exclusion under three conditions.** Suppose the label components
are finite in number above every positive diameter and the marks
cannot be joined by a finite chain of connected pieces in the
labels. At the [selected switch](SWITCH_SELECTION.md), the two
whole pairs of opposite faces cannot both have strict height
overlap while the selected full row has a free low point and its
nearby full rotations have just one sign of the transverse slope.
The [whole-face reduction](FULL_HEIGHTS.md) treats positive partial
tilts. [Localized end cuts](NEGATIVE_TAIL.md) handle arbitrarily
large negative partial tilt ratios. A
[second simultaneous gate](PAIRED_GATE.md) closes the geometric
exclusion by a finite integer calculation. The hypotheses are
important. No general existence of these free points or proof of
label regularity is assumed elsewhere.

[A cut near the projected end boundary](EXPOSED_END.md) also
pays for changes with large tilt in the full row. With a free
low point in that row, [purely axial approach](VERTICAL_APPROACH.md)
is impossible. With one weak sign of its transverse slope,
[weak height overlaps](WEAK_HEIGHTS.md) exclude every finite
common first-order direction of the other full row in that sign.
If the latter row has strict whole-face height overlap, all
nearby switches must then lie on one axis.
[Joining through the axis](AXIAL_DIRECTION.md) rules out even
a direction satisfying just the high and threshold contacts.
[The axial fiber comparison](AXIAL_FIBERS.md) excludes bounded
partial tilt divided by roll. The
[vertical ray argument](VERTICAL_RAY.md) excludes the ordering
in which every outer height of the full row is at least every
inner height, without bounding the partial tilt. Both use the
[wider gate test](WIDE_GATE.md). A single point on the opposite
threshold line suffices for both outer witnesses. The main
integer cover closed with 7,388,844,496 boxes.

With a free low point and a bounded nonempty interval of full
tilts, [the full faces have a common projection](FULL_PROJECTION.md)
in their convex hulls at the selected switch. Two distinct trial
tilts give actual aligned material contacts. Otherwise one
aligned projection or a collinear triple suffices as a witness.

With a bounded interval of full tilts, [two simultaneous
obstructions](ORDERED_EDGES.md) are necessary on the opposite
threshold edges of the partial row. Their signed coordinates
have a strict order, and at each point a convex combination
of active inward normals points directly out of the tube.
The transverse slope of every approaching switch is at most
quadratic in the partial tilt. The [foreign tie argument](EDGE_TIES.md)
retains the obstructions even after omitting the redundant height
at the switch before taking the closure at each point. Both
contacts are extreme along their respective threshold lines and
each lies on a tied inner edge at another rotation.
At either edge a [supporting cone](EDGE_CONE.md) controls how the
whole material can approach that point from the missing side of
the threshold line. A two-pose example there distinguishes
obstructions to prescribed axial motion from obstructions to every
inward displacement.
[Independent rotations on the two labels](EDGE_MASS.md) give
positive contact mass on a single such pair. They give a
certificate at each end using at most three actual active
normals, including a foreign tie. The common contact law gives
positive mass to foreign ties there.
[Projection along the second inner normal](PAIR_PROJECTION.md)
rules out a certificate of size one or two at either point.
Thus each endpoint requires three independent normals besides
the transverse one, including at least two inner branches.
The argument uses the short box bounds, a translated intersection
estimate and a [finite cover](pair_projection_check.cpp).
[Lean](PairProjection.lean) checks the stated algebraic steps.
[Compression of the sections near an endpoint](EDGE_CLAMP.md)
gives a further alternative at the outer point of a positive
atom and simultaneously at the inner point in the reverse case.
Either at least two distinct pairs of tied forms are present
or both forms of a tie and a third locally compulsory wall
certify the outward direction. This uses a continuous change
of material that need not be injective at the endpoint.

[Projection onto rotations with one fixed row](AXIS_PROJECTION.md)
gives an additional ordering restriction if the high contacts of
the full row straddle strictly. For $Y(o)\le1\le Y(b)$ the two
threshold sets have overlapping convex hulls on the transverse
axis. For $Y(o)\ge1\ge Y(b)$ the conclusion holds under either
of two conditions on the low end. This projection uses only
connectedness, freeness and the contact data.

[A supporting half-space at a tie](PINCHED_GATE.md) excludes
one of the certificates in the section compression argument
when the two threshold intervals intersect. The two inward forms
of a tie and a third wall containing the entire body cannot point
out of the tube in positive combination. The
[complete run](PINCHED_GATE.md) closed all 512 parts of the second
cover in 4,024,907,860 boxes. The note documents the changes to the
[integer checker](pinched_gate_check.cpp) since that run.
[Lean](PinchedGate.lean) checks the listed scalar steps.
The cases of a conditional third wall and of several ties remain.

For the first order above with at least one strict height
difference, [a cut at a fixed tilt](TILT_CUT.md) bounds the
smallest retained roll by a width excess and the cost of a cut
at the low end. The estimate permits a different roll over
every tilt. If the end reaches $X=1$, the high pairs in the
full row straddle strictly and the two intervals of threshold
coordinates meet only at $\min A=\max B_0$, the
[quadratic estimate](TILT_GAP.md) forces full poses with
$u=o(x^2)$. The bound improves to $u=O(x^3)$ along a sequence
under the indicated one-sided bounds on the material.

[Removing just one label](SWITCH_SECTION.md) tests a switch
approached by other switches. Assume strict height straddling by
the high contacts in both rows and one free low point in each.
Then either both rows have collinear projected contacts and both
signs of full approach, or the entire trace is locally one-sided.
In the latter case both ends have positive area. In **each** row
an outer point is below one and a point at height one on the inner
face is separated from every strictly high contact by a linear
functional. There is no inward hypothesis at the thresholds.

[Selecting a subtrace](SWITCH_SELECTION.md) in the infinite transfer
case isolates a label whose single-label points near the limiting
switch belong to shrinking components avoiding that switch.
[Replacing the components separately](SWITCH_BARRIERS.md) rules out
a unique limiting full tilt in that label in the one-sided case
above. For several tilts, [the interval argument](SWITCH_FIBERS.md)
requires two distinct threshold points in the other row. They lie
on opposite sides, allowing one equality, of the largest signed
transverse coordinate on the outer face. Every first-order full
tilt in that other row is strictly positive and negative partial
tilt ratios occur arbitrarily close to the switch.

[A cut following a threshold](THRESHOLD_LEVELS.md) excludes the
case of just two threshold points. [Comparing at each upper
point](LOW_THRESHOLD.md) requires at least **two** threshold
points strictly below the maximum signed transverse coordinate of
the outer face, as well as one at or above it. At two distinct
lower points the [local height profiles](THRESHOLD_PROFILES.md)
must have different lower and upper limiting rates of growth.
All the upper rates are bounded by a common constant. At two such
points a [combination of the active normals](THRESHOLD_NORMALS.md)
must point strictly out of the transverse face and strictly up
with zero remaining component. The combination requires gates
of other poses. These results use the selected label and the
one-sided hypotheses above.

[A planar cap](THRESHOLD_CAPS.md) reduces the alternatives at
two oscillating lower contacts to a foreign tie or a single
planar gate branch. [The projection bound](PLANAR_GATE.md)
excludes one whole sign of the companion in the second case.
It uses the volume bound $V>1.9294$ and a
[rational scalar check](planar_gate_check.py). For the remaining
sign, [integration over sections](BACKWARD_GATE.md) requires
$a>.8$ in the normal $(-a,b,0)$, and $a>.85$ if both rows have
free low points. The [section checker](backward_gate_check.py)
uses exact rational arithmetic. A [compulsory oblique pose](OBLIQUE_GATE.md)
and an [integer cover](oblique_gate_check.cpp) then exclude the
whole remaining range, using only the first free low point.
Consequently at least two oscillating lower contacts under these
hypotheses must have foreign ties.

[A common displacement](THRESHOLD_GATE.md) tests all active
normals at the larger of the two contacts. The
[first finite cover](threshold_gate_check.cpp) leaves only
backward gates with opposite axial signs and with the specified
bounds on their slopes. The [second finite cover](paired_gate_check.cpp)
excludes those gates using the compulsory oblique pose. Neither
calculation assumes a free low point in the second row.

[Replacing whole components](SWITCH_RECENTER.md) shows that the
lowest threshold contact has a matching point on the outer face
of the convex hull. For a nontrivial interval of full tilts in
that row the matching point belongs to the material itself.

With free low points in both rows, [the opposite label](OPPOSITE_SECTOR.md)
contains a continuum through the limiting switch separated in
tilt from all nearby switches. The selected full row has an
actual unit chord at a unique projection of height at most one.
[Matching full rows](ROW_MATCHING.md) uses the continuum to
complete whole connected families of nearby full rows to exact
switches. If the chord is strictly low, these switches are all
connected to the limiting one within the opposite label.

[The end area inequalities](END_VARIATION.md) apply to any unmarked
switch with two unit widths. They bound the gain on free faces
by integrating the adverse part of the change in height over the
ends. Moving just one label tests the opposite end alone. In the
one-sided case above, if one row admits zero tilt in the common
roll direction, every full first-order tilt in the other row must
be strictly positive.

[The free sector argument](FREE_SECTOR.md) gives a consequence
requiring no specified slope directions. In each row suppose the
outer contact is a single free point, there is a free inner point
below height one and two inner heights above one strictly straddle
the outer height. Then this switch is impossible. The line equations
and the two signs of approach follow from the endpoint distribution,
so the exclusions below apply.

[The projected area comparison](HEIGHT_CHARGE.md) excludes a switch
satisfying hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement)
when both contact lines have nonzero slope. The proof needs no inward
direction at either threshold. It uses the two free isolated outer
points, the free low contacts, the line equations, strict high
straddling and approach by full poses from both sides in each row.

[The exclusion for exactly one horizontal line](FLAT_EXCLUSION.md)
uses the same hypotheses 1 and 2. [Two cuts on the horizontal row](REVERSE_CUTS.md)
control the opposite inner support. [The bottom comparison](REVERSE_HEIGHTS.md)
forces a bottom point of positive abscissa in the order with the
horizontal line second. On one slope sign [the signed integral](REVERSE_FLUX.md)
then contradicts the area of a strip on the second outer graph.
The [horizontal exclusion](HORIZONTAL_EXCLUSION.md) covers the last
pair of slopes. Thus no relaxed maximizer has a switch satisfying
hypotheses 1 and 2 together. Deriving or replacing these hypotheses
at a general obstruction remains open here.

[Trimming at the tube end](END_TRANSFER.md) bounds the two inner
supports across a gap in either outer support. It works for any
line coefficients, including two horizontal lines, without inward
directions at the thresholds. For the centering of a partial row
it places any necessary cut on the unconditional height support
at that end. It does not estimate the change of the other gate
when the full row moves.

[An inward direction at one threshold](ONE_THRESHOLD.md) now suffices
for the local exclusion, for all line coefficients. Under hypotheses
1 and 2 both thresholds therefore belong to every minimal connected
subset of full volume. At each, some active inward normals of the
original tests have a positive dependence, counting both branches
at a tie.

For two horizontal lines, [the two end projections](HORIZONTAL_ENDS.md)
are forced without any threshold directions. Every top point has
$x=\alpha_2$ and every bottom point has $z=\alpha_1$. The proof
groups the slope intervals by the first return to small width
margin. It leaves the other coordinate on each end undetermined.

[The projected area bound for horizontal rows](HORIZONTAL_POWER.md)
then gives $L_i(P)=O(P^{1/\sqrt2})$ and $\omega_i(s)=O(s^{\sqrt2-1})$
for both singletons. A maximal slope with small intercept exposes
a rectangle covering a fixed fraction of a height interval.

[Paired slopes on both horizontal rows](HORIZONTAL_PAIRS.md) force
full oscillation of the normalized support on both signs. Each row
has two strips with opposite tilts and the same limiting ratio of
tilt to scaled slope as the relative strip width goes to zero. If
the opposite end corner is absent, that ratio must be negative in
the corresponding order.

[A tilted cutoff on the second graph](HORIZONTAL_CUT.md) shows that
if one inner corner at an end is missing, the opposite end consists
only of its inner corner. The cut counts the whole first contact
facet at its last slope. Its mean transverse coordinate is bounded
by contraction toward a contact point near the singleton.

[The positive-tilt strip](HORIZONTAL_EXCLUSION.md) uses that corner
to bound the mass of inner contacts with a full first row. The other
contacts require a tilt outside the range of a full row. Centering
only the partial copy gives a contradiction by comparing gradients
on the strip, either by rescaling or by line integration.

### Intermediate estimates with one horizontal contact line

[The weight comparison](FLAT_ROW.md)
forces full oscillation on both sides in the other row. It also
bounds the height intervals on its free outer graph, again without
inward directions at the thresholds. [The reverse estimate](FLAT_CHARGE.md)
bounds one side of the horizontal graph. When the first margin has
quadratic size, the second margin is either controlled by the inner
support or separated from zero on the quadratic scale. The latter
case fixes a signed mean of the outer contact coordinates.
[A replacement on a closed interval](FLAT_BAND.md) joins the two
labels to a common arc when both centered margins are positive
on the quadratic scale and the second one is small at both ends.
[Two cuts and a contraction on a face](FLAT_CUTS.md) turn the mean
constraint into a uniform pointwise estimate on the second graph
when both margins are large. For $0<kD<1$ this excludes both signs
of the second height derivative on the interior scale range of a
two-sided first gap.
[Integrating the second moment](FLAT_FLUX.md) gives another
necessary condition. With the first contact line nonhorizontal
and the second horizontal, either the entire top has the same
first coordinate as the second threshold, or both the first bottom
corner and the first threshold are present. If the top is not
aligned, [the bottom extremum](FLAT_EXTREME.md) gives the additional
restriction $kD\le1$ on the opposite inner height gap. In the
case of equality, [the moment about the common direction](FLAT_PARALLEL.md)
bounds the projected area in terms of the opposite height and
the support at the lower end of a gap. [A second comparison](FLAT_MODULUS.md)
works without such a gap when $kD=1$. It gives power bounds on the
heights of both free graphs and controls the area of the second
graph where its width margin is at least a fixed multiple of the
squared slope. [Signed integration on the first graph](FLAT_SIGNED.md)
improves this area bound on slope signs where the selected bottom
misses the first corner or the selected top misses the second one.
When both signs qualify, the two modulus exponents improve to
$3/8$ and $1/5$.
[The end boxes](FLAT_ENDS.md) yield stronger power bounds in this
one-horizontal-line setting for every $kD$, on both signs, including
when both ends meet the corners. If $k>0$ or a bottom point has $x>0$,
both modulus exponents reach $\sqrt2-1$.
[A height comparison on a two-sided gap](FLAT_HEIGHTS.md) controls
the second singleton in terms of the first when $kD\ne1$ or a
bottom point has $x>0$. With such a bottom point the minimum top
abscissa is $\alpha_2$. For $kD\ge1/2$ every top abscissa then
equals $\alpha_2$.
[Matching both slope signs](FLAT_MATCHING.md) improves this condition
to $kD>1/(2+4A_*)$, where $A_*=(M_1-Y_{01})/(Y_{01}-1)$ and $M_1$
is the largest height on $x=0$. A top point with $x>\alpha_2$ and
$0<kD<1$ also forces a quadratic interval of the scaled second support.
[The high contact argument](FLAT_HIGH.md) applies to all values of
$kD$. Somewhere on the horizontal inner line at $Y_2\ge Y_{02}$
there must be no common strictly inward direction. On minimal material
there is a different rotation with a tied gate there and $Y_{02}<H-2/5$.

### Further switch estimates

* [A fixed axis](AXIAL_TRANSFERS.md) and
  [the rescaled comparison](ROLL_LIMIT.md) illustrate the argument.
  [Varying axes](TILTED_ROWS.md), [the volume comparison](TILTED_COMPARISON.md)
  and [the energy identity](SCALE_IDENTITY.md) allow several
  rotations over the same parameter.
* [One row](ONE_ROW.md) suffices if it has positive lengths of
  outer and low inner contacts, subject to the direction and
  strictness hypotheses there. [The face test](SWITCH_FACES.md)
  derives the contact lines under specified conditions.
* [A single outer point](SINGLE_OUTER.md) forces a threshold
  contact on the other row. [Oscillation](OSCILLATING_SUPPORT.md)
  and [the moment equations](SWITCH_TORQUE.md) give restrictions
  on the centered supports. The [area estimate](GAP_AREA.md)
  and [two-scale argument](NO_ISOLATED_PAIR.md) exclude a pair
  of free isolated outer contacts with strict high straddling,
  two-sided approaches and the stated end and threshold conditions.
  [A correction using both rows](END_CORRECTION.md) permits
  contact at the opposite end when both line slopes are nonzero.
* With inward directions at both thresholds,
  [both slope signs](BOTH_SIGNS.md) require full oscillation.
  [Cutting a band](ANGULAR_CUTS.md) and
  [comparing inner chords](INNER_CHORDS.md) yield a
  [finite volume contradiction](FINITE_PATCH.md) for two
  nonzero line slopes, including simultaneous end contacts.
  For two nonzero slopes, [cuts on either side](SIGNED_CUTS.md)
  give the opposite inner support estimate without any inward
  assumption at either threshold. The final change of the
  outer graph still requires a separate check at the other gate.
  If exactly one line slope vanishes, [cuts at selected
  scales](CURVATURE_CUTS.md) bound the opposite inner support
  without inward assumptions at either threshold when the first
  slope is nonzero. The [second order height estimate](ONE_ZERO.md)
  uses an inward direction at the second threshold for the area
  bound on negative tilts.
  [A strip on the free graph](NEGATIVE_TILTS.md) shows that
  this one tilt sign suffices.
* [Closing the change at small width margin](SMALL_MARGIN.md)
  excludes the isolated pair for **all** line slopes, including
  two zero slopes. A single chord bounds the other inner support.
  The argument still assumes free contacts, strict high straddling,
  two-sided approaches and inward directions at both thresholds.
* For two nonzero slopes [the approach to a threshold](THRESHOLD_APPROACH.md)
  drops the inward assumptions on minimal material. It forces
  either a specific alignment with the end of the body or a
  second inner corner at the threshold, approached by other
  gates. The test applies at both thresholds, with the other
  hypotheses about the two isolated contacts still in place.
* [Three probes of the other row](PRESSURE_STRIPS.md) bound
  the pressure on the first outer graph unless the second
  transverse pair also carries weight near the height threshold.
  This estimate uses the two nonzero slopes and a nonzero
  first-order change of height. It needs no inward direction
  at either threshold.
* [Ordering the height gates](ORDERED_PRESSURE.md) also bounds
  the exceptional packets when the top support has the stated
  strict rates and the bottom satisfies a separation condition.
  [Choosing an outer height](OUTER_HEIGHTS.md) then excludes
  the two isolated free contacts when the estimates hold in both
  rows on both signs, even in the presence of other inner corners
  at the thresholds. The line slopes must be nonzero here.
* [Cutting the partial planes](PARTIAL_PLANES.md) removes the
  bottom condition. [A signed change of the other outer graph](OUTER_FLUX.md)
  also handles a selected top point aligned in the first transverse
  coordinate. For two nonzero slopes, one of the two threshold
  points must therefore have exactly the same value of
  $G=\kappa_1 x+\kappa_2 z$ as a selected end support, in the
  corresponding row order.
* [Comparing the two outer heights](HEIGHT_WINDOWS.md) fixes
  the sign of any such alignment and bounds the height interval
  with small slope on one side of either singleton by the
  interval at the other. At slope bound $P$ the opposite
  bound can be taken as $K P^2$ for a fixed $K$. The estimates still use
  hypotheses 1 and 2 of the gap estimate and two nonzero line
  slopes.
* [Using a plane on both sides of its contact](TWO_ALIGNMENTS.md)
  then forces the alignment at **both** ends. The ratio of the
  corresponding outer height scales must have lower limit zero
  and infinite upper limit. [Restricting the integral](OUTER_FLUX.md#restricting-the-integral-to-the-opposite-heights)
  gives a further factor tending to zero in both the height
  bound and the argument of the opposite height function.
  No continuity of the inverse height functions is assumed.
* [Two patches at comparable slopes](PAIRED_WINDOWS.md) yield
  full oscillation on both signs in each row with two nonzero
  line slopes. They also determine which side of the outer
  contact contains every maximizer at the selected scales.
* [The opposite graph](PAIRED_PLATEAU.md) skips a whole
  interval of derivative values on both sides. The proof uses
  a necessary condition on each balanced rotation.
* [Forces above the threshold](HIGH_PRESSURE.md) show that in
  both rows the outer height lies in the closed convex hull
  of inner contact heights where the active branches admit
  no common strictly inward direction.
* [The largest slope below a cutoff](HEIGHT_CHARGE.md#the-largest-slope-below-the-cutoff)
  forces a rectangle on the opposite graph. The moment equations
  require more area on the first graph than its height allows.
  The separate argument with inward directions in
  [the small margin comparison](SMALL_MARGIN.md) also covers zero
  line slopes.

The freeness, height, line and approach hypotheses are not known
to hold at all limiting switches.

## A single moving slab

* [Centered slabs](CENTERED_SLABS.md) give a special case.
  [Moving slabs](MOVING_SLABS.md) pairs the two projected surface
  measures and proves a local statement about straight edges.
  Its [material argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
  explains why small local cuts in the specified settings keep
  the surviving material in a single component.
* [Section moments](SLAB_MOMENTS.md) compute projected area and
  its first moment by two derivatives in the slope chart. The
  combined second moment of the sections has a locally Lipschitz
  representative under the stated free-face hypotheses.
* [Paired comparison](SLAB_COMPARISON.md) gives uniqueness from
  boundary values when both pairs satisfy the width test on
  the same set carrying both area measures. A sharp scalar
  estimate also bounds the effect of width violations on the
  other pair's area measure.
* [A second variation for moving slabs](SLAB_ENERGY.md) uses
  the energy of planar sections. It gives an explicit bound on
  the length of a great circle interval of thin exposed faces
  when the affected sections are isolated.
  [Stability in both slope coordinates](SLAB_STABILITY.md)
  gives a quadratic inequality on the subgradient graphs of
  both supports, including the singular parts of the Hessians.
* [A line limit](SLAB_LINE.md) treats rescalings in which all bounded
  used slopes approach a line. In the finite support-function limit
  a nonzero common area cannot have bounded support or extend to
  infinity in both directions. The latter exclusion allows arbitrary
  drift of the centers of the two contact intervals.
  [Bypassing a region](SLAB_BYPASS.md) shows that its area support
  must lie on every limiting allowed continuum that reconnects
  the used boundary slopes. [The strip theorem](SLAB_STRIP_LIMIT.md)
  excludes two infinite tails of the area support anywhere in a
  strip, even with other used slopes outside it. If all used limits
  lie in a strip and the local family contains the allowed disks
  meeting it, the limiting area measure is zero. A
  [second calculation](SLAB_STRIP_LIMIT.md#direct-check-of-the-finite-gain-in-11)
  gives the strict gain in the drift case at a fixed displacement.
  [Lean](SlabStripLimit.lean) checks the indicated scalar steps.
* [Profiles at straight faces](FACE_PROFILES.md) give unique
  quadratic limits at two opposing segments under strict
  overlap and the local hypotheses. Area and first moment
  determine the coefficients. The last section excludes a
  separated transverse graph ending at such a pair.
* [Transverse connections](SLAB_STRIPS.md), [paired contact curves](SLAB_CURVES.md),
  [strip comparisons](CURVE_STRIPS.md) and [crosscuts](SLAB_CROSSCUTS.md)
  lead to [an almost everywhere orthogonality condition](LIPSCHITZ_CONTACTS.md).
  [The quadratic limits](QUADRATIC_LIMIT.md) determine both
  two-dimensional support expansions at almost every point
  where both velocities are nonzero, including unused directions.
  [An entire increasing graph](GRAPH_LIMIT.md) also forces
  splitting in finite magnifications with the two quadratic lower
  bounds, without assuming singleton faces along the limiting
  graph. The [two interval laws](GRAPH_LAWS.md) control the
  possible [additional branches](GRAPH_BRANCHES.md) and
  [unbounded transverse intervals](GRAPH_TAILS.md).
  [Convergence of the contact curves](GRAPH_SCALES.md) suffices
  on a sequence of scales with no a priori support bound, even
  when singleton physical faces at the limiting normal are
  unknown. The curves must carry zero paired area.
  A [rectangular replacement](RECTANGLE_CUT.md) then bounds the
  projected contact area by a power $5/4$ of the normalized
  expansion error times the squared radius of the square.
  [A second magnification](ANISOTROPIC_LIMIT.md) bounds that
  error linearly by the transverse displacements of the contact
  curves with a weight on larger scales. It uses a single
  horizontal segment to bypass a possible atom.
  [Averaging the four edges](AVERAGED_CUT.md) gives another
  proof and improves the error with respect to the supports
  of the actual curves, including a power estimate.
  [Growth at infinity in a planar limit](SLAB_GROWTH.md)
  forces the two graphs onto the coordinate axes if their
  transverse displacements are $O(R^{1/5})$ on windows of
  radius $R$. This uses the small cones and positive speed
  bounds, with no continuity assumption on the speed ratio.
  [Keeping the displacement amplitude](SLAB_ENVELOPE.md) gives
  a lower bound $cR^a/(\log R)^d$ along a sequence for nonzero
  curves, with $a=(5\sqrt{17}-19)/8$. If the displacement is
  $o(R^{3/11})$, the mean square oscillation on intervals of
  radius $R^{4/11}$ tends to zero.
  [Alternating vertical and horizontal steps](STAIRCASE.md)
  exclude area near a transverse zero of a first-order width
  limit. For the indicated angular profiles, remaining zeros
  are critical or force a flat interval of the zero graph.
  The [mixed chords](PAIRED_CHORDS.md) use points on different
  contact pairs.
* For a constant contact, [vertex rigidity](VERTEX_RIGIDITY.md)
  forces **every Lipschitz limiting arc** in this setting to lie
  on a great circle. It extends the [smooth proof](FIXED_VERTEX.md)
  and [its transverse comparison](VERTEX_CROSSCUTS.md) by bounding
  the curvature from the opposite side and integrating in the
  tangent slope. In [the great circle case](STRAIGHT_VERTEX.md),
  [an energy estimate](VERTEX_ENERGY.md) shows that near the
  vertex regular normals tilted towards the approaching sets
  must leave every compact subinterval of the selected arc
  in the horizontal slope coordinate.
  [First changes of sections](VERTEX_LATITUDES.md) rule out a
  positive jump at the start of growth on almost every reflected
  section. At small tilts carrying pressure over a typical section
  the allowed longitudes at that latitude have diameter at most
  $K t(1+|\log t|)^3$.
  [Replacing separated longitudes](VERTEX_REPLACEMENT.md) controls
  the projected area on the entire scale, even on exceptional
  sections. In a rescaled layer any limiting area measure is
  supported on a single Lipschitz graph over the rescaled height.
  [The conditional means on this graph](VERTEX_LIMIT.md) are
  determined by the gradient of the limiting comparison function.
  The area projected to rescaled height has bounded density.
  At a [free endpoint of the horizontal normal interval](CONE_ENDPOINT.md)
  reached by the arc, both exposed faces are singletons.
  A [cut at an interior slope](ENDPOINT_CUT.md) then recovers
  an upper support estimate at every small tilt under an
  angular condition at the endpoint. A [lower bound on
  area](ENDPOINT_AREA.md) and a [cut at the last used
  slope](ONE_ENDPOINT.md) exclude the straight arc when
  **one end** satisfies these hypotheses.
  [Exterior slopes](EXTERIOR_SLOPES.md) also allow a
  sufficiently narrow sector of positive tilts beyond that end.
  For two moving
  contacts see [additional supporting planes](SECOND_PLANES.md),
  [the covering estimate](THIN_STRIPS.md) and
  [the cubic comparison](CUBIC_CONTACTS.md).
* [Area in material coordinates](MATERIAL_STRIPS.md) and
  [averaging the two cuts](AVERAGED_CUTS.md) give a comparison
  retaining the limiting arc. [Removing the limiting arc](OPEN_BOTTOM.md)
  gives a stronger gain and a density estimate for obstructions.
  [Oblique connections](SMOOTH_CROSSINGS.md) exclude **all**
  approaching continua on a smooth subarc with both contact
  speeds positive, under the isolated slab and strict fixed
  test assumptions. No assumption on the distances between
  successive continua is needed in this case.
* [Measurable speeds](MEASURABLE_SPEEDS.md) allow both speeds
  to vary discontinuously between positive bounds if the unit
  tangent fields are Lipschitz. A [density estimate](DENSITY_SET.md)
  only needs a positive cubic coefficient on a set of positive
  length. The [comparison for arbitrary crossings](ROUGH_CROSSINGS.md)
  then excludes this case as well.
* [Finite turning](FINITE_TURN.md) excludes a nonstationary
  pair of $C^1$ contacts if the unit tangents have bounded
  variation on any open piece. There is also an exclusion
  when at least one contact has another supporting normal
  at each parameter, under the stated continuity and speed
  assumptions. General limiting contacts need not be known
  to satisfy any of these regularity hypotheses.
* [Turning with jumps](TURN_WITH_JUMPS.md) removes continuity of
  the BV frame and the tangent hypothesis on the normal arc.
  With the positive speed bounds and directions in small cones,
  every subarc must receive area arbitrarily close on both sides.
* [An extreme direction](ROUGH_EXTREME.md) excludes two-sided
  power bounds on oscillation with any exponent strictly between
  zero and one. A [quantitative test](ANGULAR_WORK.md) and a
  [running minimum](RUNNING_MINIMUM.md) exclude Hölder frames
  of exponent at least $9999/10000$ with the same positive
  speed bounds, even without a lower oscillation bound or a
  finite variation assumption.
* [Lower parabola contacts](PARABOLA_CONTACTS.md) use small
  cones with merely measurable tangent fields and a Lipschitz
  speed ratio. The projected contact curve must rise faster
  than the power $1+719/720$ along a sequence at some lower
  contact with each sufficiently curved parabola family on
  every open subinterval. This tests the curve at its contacts
  without requiring a modulus for its derivative.
* [One-sided displacement orders](POWER_CONTACT.md) use a
  two-sided upper bound and one-sided lower bound with nearby
  exponents anywhere between one and two. Under the preceding
  hypotheses some lower contact in every such family must have
  a one-sided logarithmic order equal to one or no order on
  that side. The supporting-plane argument itself uses an
  integral inequality and can apply to discontinuous speed ratios.
* [Horizontal material sections](VALLEY_FLUX.md) at these lower
  contacts force a positive contribution from projected faces
  of strictly positive slope, with a lower bound averaged over
  logarithmic scales. In particular the area on the indicated
  side cannot be carried by countably many nondecreasing graphs
  in the centered normal coordinates and vertical lines.
* [A half ray of selected contacts](HALF_RAY.md) in a planar
  limit confines the two whole material domains to two half-planes.
  With a Lebesgue value of the speed ratio, linearity of the
  magnified curve on one half-line forces the split quadratic
  limits everywhere. One one-sided derivative therefore suffices
  at that base under the small cone and speed hypotheses.
* [Radial integration of projected area](RADIAL_AREA.md)
  bounds the defects of homogeneity of the individual samples
  using a signed integral of the two conditional means. A finite
  lower limit of that integral gives homogeneous support limits
  on sides of positive limiting area. It gives unique split
  quadratics at a lower contact under the hypotheses there.
  No general bound on the signed integral is assumed elsewhere.

These arguments have local hypotheses. They do not cover arbitrary
tight planar gates, all limiting continua, or all possible rates
of approach to a limiting arc.

## Verification

[AxisProjection.lean](AxisProjection.lean) checks the changes
of the two tests in the projection to one fixed row.
[TiltGap.lean](TiltGap.lean) checks interpolation at a fixed tilt,
the box at the end, the size of a violating pair, the change
of tilt and the fourth-order error in the transverse test.

[GraphLaws.lean](GraphLaws.lean) checks the second Jacobian, the
normalized mass and moment equations, both signs of their cancellation,
the triangular moment estimate, the critical radius ratio and scalar
estimates for the gap and diagonal changes in the graph argument.
[NarrowCut.lean](NarrowCut.lean) checks the coordinates,
boundary exclusion, interpolation and area estimates for the
second magnification.
[AverageEdge.lean](AverageEdge.lean) checks localization of
the minimizing slope, the section inequalities, the interval
of gain and the balance of exponents in the averaged cut.
[SlabGrowth.lean](SlabGrowth.lean) checks the two-scale powers,
triangle estimate and the lower cutoff for the growth exponent.
[SlabEnvelope.lean](SlabEnvelope.lean) checks normalization and
iteration, the logarithmic lower bound from a tail comparison,
the window exponents and the estimates for nested chords.
[Staircase.lean](Staircase.lean) checks the sum over a finite
chain, the step obstruction and the identities for a flat
interval in the limiting graph.
[AngleGrowth.lean](AngleGrowth.lean) checks the transverse
ratios, offset estimates, the two-scale powers, running
minimum and the sign estimate used in the mixed chord.
[ParabolaContacts.lean](ParabolaContacts.lean) checks the
one-sided sample formula, growth estimate, cut powers,
lower slopes, orientation and integrated chord coefficient.
[PowerContact.lean](PowerContact.lean) checks the second sample
estimate, propagation to the right endpoint, exponent choices
and scalar comparisons in the cut at a single contact.
[ValleyFlux.lean](ValleyFlux.lean) checks the order of the
two samples, the horizontal flux and cut identities, the strip
area estimate and the integrating factor for the levels.
[RadialArea.lean](RadialArea.lean) checks the signs in the
half-ray argument, the radial identities and the estimates for
the derivative in logarithmic radius.
[VertexLimit.lean](VertexLimit.lean) checks bounds for the change of
tilt, the envelope, the signed variation and the secant comparison.
[VertexReplacement.lean](VertexReplacement.lean) checks the reflected
loss inequality, the interpolation and slack estimates, the increment
test on a line and the scaled area comparison.
[VertexLatitudes.lean](VertexLatitudes.lean) verifies the comparison
at a sampled slope, strict minimality at a putative first jump,
the bin estimate and the comparison at equal latitudes.
[OrderedEdges.lean](OrderedEdges.lean) checks the new end witness
and steep inclination estimates, the displacement at a weak outer
witness, the height and transverse comparisons, the confinement
of tangent directions and the quadratic roll bound.
[EdgeMass.lean](EdgeMass.lean) checks the interpolation inequality,
the two tilt regimes and the measure arguments from signed torque
to a positive atom among countably many candidates. The construction
of the law on the two copies and the geometric finiteness of the
candidate list are proved in [the accompanying note](EDGE_MASS.md).
[EdgeClamp.lean](EdgeClamp.lean) checks the signs, layer
comparisons, area cost and residual mass inequality in the
[section compression](EDGE_CLAMP.md).

The geometric arguments are written proofs. The Lean files check
specific auxiliary statements, including topological lemmas,
separation of a linear space of tests, inequalities used for the
changes of motion, and bounds on the exponents and constants.
They are outside the published theorem's import graph.
[TwoCubes.lean](TwoCubes.lean) checks the tail bounds, the diagonal
gate identity and the final scalar estimates in the
[opposite contact argument](TWO_CUBES.md).
[ShortTube.lean](ShortTube.lean) checks the two square projection
estimates, the slab comparison and the diagonal loss bounds in
[the length test](SHORT_TUBE.md).
[NegativeTilts.lean](NegativeTilts.lean) checks the estimates on
the end strip, the lift and the change of transverse excess in
[the signed tilt argument](NEGATIVE_TAIL.md).
[ThresholdGate.lean](ThresholdGate.lean) checks the displacement
inequality, the signs of the support identities, the fiber
truncation estimate, the density inequality and the coefficients
of the remaining gates in [the threshold reduction](THRESHOLD_GATE.md).
[TubeEnd.lean](TubeEnd.lean) checks the coefficient and fiber bounds
in [the exclusion at a tube end](TUBE_END.md).
[SideDepth.lean](SideDepth.lean) checks the clipping bound and the
polynomial certificate in [the shifted estimate](SIDE_DEPTH.md).
[FrameRates.lean](FrameRates.lean) checks the
normalized middle row derivative and its decomposition in
the two transverse rows, including the specialization in
[the second order calculation](ONE_ZERO.md).
[SwitchSection.lean](SwitchSection.lean) checks the end cut,
ordering of the tilts, separation at the threshold and comparison
of opposite directions in [the one-label change](SWITCH_SECTION.md),
and the determinant argument for [a free sector](FREE_SECTOR.md).
[SwitchBarriers.lean](SwitchBarriers.lean) checks the compact graph
argument, the two-test alternative on an interval, and separating
inequalities for [the component replacement](SWITCH_BARRIERS.md)
and [its interval version](SWITCH_FIBERS.md).
[ThresholdLevels.lean](ThresholdLevels.lean) checks the selection of
a comparison radius, estimates for the two tilts and the separation
of a component in [the threshold cuts](LOW_THRESHOLD.md).
[EndVariation.lean](EndVariation.lean) checks both frame derivatives,
protection of the height alternative, the length bound for an arbitrary
family of cuts on a line and the integral sign test in
[the end area inequalities](END_VARIATION.md).
[CutBounds.lean](CutBounds.lean) checks the coordinate and
scalar comparisons used in [the angular cuts](ANGULAR_CUTS.md),
[the cuts at selected scales](CURVATURE_CUTS.md) and
[the volume comparison](FINITE_PATCH.md).
[SmallMargin.lean](SmallMargin.lean) checks the complementary
frame derivative, the stopping estimate and the scalar bounds
for the height, volume and chord in [the general case](SMALL_MARGIN.md).
[EndTransfer.lean](EndTransfer.lean) checks the two projection bounds,
line estimate and variance comparison in [the end cut](END_TRANSFER.md).
[HorizontalEnds.lean](HorizontalEnds.lean) checks the signed top comparison,
two area inequalities and the finite sum over occupied scales for
[the horizontal lines](HORIZONTAL_ENDS.md).
[HorizontalPower.lean](HorizontalPower.lean) verifies the signed projection,
weight estimates, rectangle and crossing comparisons and the scalar
induction step for [the inverse heights](HORIZONTAL_POWER.md).
[HorizontalCut.lean](HorizontalCut.lean) checks the cutoff with equality,
support comparison, scalar facet bound, projection identity and moment
estimates in [the corner argument](HORIZONTAL_CUT.md).
[HorizontalExclusion.lean](HorizontalExclusion.lean) verifies the
corner box, tilt separation and scale arithmetic for
[the two horizontal lines](HORIZONTAL_EXCLUSION.md).
[PressureStrips.lean](PressureStrips.lean) checks the height,
aperture, determinant and scale estimates of
[the three probes](PRESSURE_STRIPS.md).
[OrderedPressure.lean](OrderedPressure.lean) checks the signed
comparisons, the finite weighted mean and an interval overlap
test in [the ordered argument](ORDERED_PRESSURE.md), as well as
the absorption at the [selected scale](OUTER_HEIGHTS.md).
[OuterFlux.lean](OuterFlux.lean) checks the position formulas,
the correction, the two horizontal probes and the choice of
scale in [the signed comparison](OUTER_FLUX.md).
[HeightWindows.lean](HeightWindows.lean) checks the orientation
signs, the short interval calculation and the scalar bounds in
[the height comparison](HEIGHT_WINDOWS.md) and
[the two end alignments](TWO_ALIGNMENTS.md).
[HeightCharge.lean](HeightCharge.lean) checks the limiting moment
calculation and the scalar rectangle and area comparisons in
[the exclusion for nonzero slopes](HEIGHT_CHARGE.md).
[FlatRow.lean](FlatRow.lean) checks the scalar weight and area
comparisons for [one horizontal contact line](FLAT_ROW.md) and
the lower join in [the curvature estimate](CURVATURE_CUTS.md).
[FlatCharge.lean](FlatCharge.lean) checks the lower moment and
projection identities, the support probes and the comparison with
an extreme inner height in [the reverse estimate](FLAT_CHARGE.md).
[FlatBand.lean](FlatBand.lean) checks the affine path, second slope
error and margin estimates in [the interval replacement](FLAT_BAND.md),
as well as the moment projection and area cancellation in
[the end alignment test](FLAT_FLUX.md).
[FlatCuts.lean](FlatCuts.lean) checks the cut direction and the
comparisons of slopes and face means in [the pointwise estimate](FLAT_CUTS.md).
[FlatExtreme.lean](FlatExtreme.lean) checks the signed bottom estimate,
projection and weaker area comparison in [the height gap restriction](FLAT_EXTREME.md).
[FlatParallel.lean](FlatParallel.lean) checks the moment components,
support and height comparisons and weight bounds for
[the equality case](FLAT_PARALLEL.md).
[FlatModulus.lean](FlatModulus.lean) checks finite support comparisons,
the two absorptions and the exponent identities in
[the power bounds](FLAT_MODULUS.md).
[FlatSigned.lean](FlatSigned.lean) checks the signed residual,
clipping and projected mass bounds and the exponent update in
[the first graph integral](FLAT_SIGNED.md).
[FlatEnds.lean](FlatEnds.lean) checks box, moment and exponent
comparisons for [one horizontal line with arbitrary ends](FLAT_ENDS.md).
[FlatHeights.lean](FlatHeights.lean) checks the probe bounds,
area comparisons and sign tests for [the two-sided gap](FLAT_HEIGHTS.md).
[FlatMatching.lean](FlatMatching.lean) checks the finite inequalities for
[matching both slopes](FLAT_MATCHING.md) and the resulting height ratio.
[FlatHigh.lean](FlatHigh.lean) checks the scale and weight comparisons
for [a high point on the horizontal line](FLAT_HIGH.md).
[ReverseCuts.lean](ReverseCuts.lean) checks the frame rates, selected
level comparisons and loss bounds in [the reverse cuts](REVERSE_CUTS.md).
[FlatExclusion.lean](FlatExclusion.lean) checks the rectangle and
interval inequalities, bottom rate, second slope change and final
area comparison for [one horizontal line](FLAT_EXCLUSION.md).
[GapArea.lean](GapArea.lean) checks the two evaluations and
the signs of the tilt terms in
[the two rectangles](PAIRED_WINDOWS.md#two-rectangles-using-one-witness).
[VertexRigidity.lean](VertexRigidity.lean) checks the second intersection
argument, the curvature estimates and the test for removing a plane
in [the fixed vertex proof](VERTEX_RIGIDITY.md).
[QuadraticLimit.lean](QuadraticLimit.lean) verifies the sign and
horizontal-line implications in [the planar limit](QUADRATIC_LIMIT.md).
[RectangleCut.lean](RectangleCut.lean) checks the scalar estimates
for the [two pairs of replacement planes](RECTANGLE_CUT.md).
[FaceProfiles.lean](FaceProfiles.lean) checks some inequalities in
the [sectional area argument](FACE_PROFILES.md).
[VertexEnergy.lean](VertexEnergy.lean) checks the scalar graph and
flux identities, as well as the slope and support calculations
in the [energy estimate](VERTEX_ENERGY.md).
[ConeEndpoint.lean](ConeEndpoint.lean) checks the mass and
section estimates for the [endpoint argument](CONE_ENDPOINT.md).
[SideDepthNumeric.lean](SideDepthNumeric.lean) checks the rational
bounds for the extremal volume of the tube-end relaxation, the
orthonormality of its frame, the area identity of its section, the
tangency of both walls and the comparison with the analytic
constants of the tube-end theorem.
[The numerical examples](SIDE_DEPTH_NUMERIC.md) include a diagonal
frame with an exact depth-dependent volume.
[BoltExtension.lean](BoltExtension.lean) verifies the continuous
lengthening of a given passage, the box diameter bound and the rational
comparison in [the lower bound](BOLT_EXTENSION.md).
[RotationBudget.lean](RotationBudget.lean) verifies the metric and
scalar estimates for [the length bound](ROTATION_BUDGET.md).
[TunnelPhase.lean](TunnelPhase.lean) checks both slab equivalences and
the sufficient [same-cell test](TUNNEL_PHASE.md).
[BranchBudget.lean](BranchBudget.lean) checks the combinatorial
projection step in [the transfer count limit](BRANCH_BUDGET.md).
The limiting arguments in that note are written proofs.
[EndpointCut.lean](EndpointCut.lean) checks the tilted section
inequality, the support and volume estimates for the cut and
the interpolation from a single end in the
[extension beyond the endpoint](EXTERIOR_SLOPES.md).

Run from the repository root with the pinned Lean toolchain.

~~~sh
lake exe cache get
python3 research/orourke-3d-sofa/attainment/verify.py
~~~

The script builds the imports, compiles the local files in a fresh
temporary directory with warnings treated as errors, checks the
named axiom reports against the three standard axioms used in this
project, and replays one combined proof export through
`leanchecker` and `lean4lean`. With previously built
dependencies one may pass `--skip-build`. The
[existing verifier](../../../results/orourke-3d-sofa/verify.py)
checks the separate series and compactness results.

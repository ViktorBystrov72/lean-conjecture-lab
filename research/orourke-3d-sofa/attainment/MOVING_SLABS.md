# Paired faces of a moving slab

This note concerns a relaxed maximizer $B$ with a marked compact connected
rotation trace $S$. Its volume is the [supremum $V$](../../../results/orourke-3d-sofa/README.md).
The result is local and permits the midpoint of a slab to vary. It also
permits other walls to cut the affected faces, subject to two conditions
below. No initial smoothness of $B$ or parametrization of $S$ is required.

Here is the main conclusion. **Almost all of the exposed surface area
carried by the moving normals is on straight segments on both sides of
the slab.** The corresponding measure on the normal sphere is carried
by countably many Lipschitz graphs. A continuum of normals approached
locally by other components receives zero such area. In particular this
last statement does not need the centering hypothesis of the
[stationary sphere argument](CENTERED_SLABS.md).

Two different arguments enter the proof. A first variation pairs surface
elements on the two sides of the slab. At a density point of normals
with two positively curved surfaces, a finite change removes all the
normals from a disk and reconnects the trace using its boundary. This
excludes a possible two-dimensional part of the paired area measure.

## The local assumptions

Work with the [two labels](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md).
For definiteness use the full slab of the lower label. The upper one
works by the proper change of coordinates $(x,y,z)\mapsto(-z,-y,-x)$.
Take an open cap $O$ strictly smaller than a hemisphere, and identify
the antipodal cap with it by reflection. Take a slightly larger closed
cap $J$ still strictly smaller than a hemisphere. Write $W$ for the
**actual** lower slab normals on $S$ in $J$ up to sign. Thus $W$
is compact. Keep both supporting planes of $B$ for each of these
normals, even when their distance is less than one. These are the
moving tests. They imply the full unit-width test.

The fixed tests consist of all the other wall clauses, with their old
positions in material coordinates. Use the two outer walls of the
bending plane and the reentrant disjunction at a turn, the remaining
slabs and the two pairs of marked transverse widths. Use a separate
copy of each label present, and take the closure of the fixed family.
The remaining slabs can include the ones at the rim of $J$.
As usual the diameter bound $\sqrt{33}<6$ leaves room for small body
changes. The distant height cutoffs need not be added.

Use the following assumptions on $O$.

1. Each lower rotation on $S$ with slab normal in $O$ up to sign
   belongs to that label alone, is unmarked, and has a strict planar
   gate on $B$. Strict means that the maximum of the smaller of the
   two normalized gate differences over $B$ is less than one.
2. At every point of $B$ on either moving plane of a normal in
   $W\cap O$, there is a direction strictly inward for all active
   tests there, including any fixed ones. A half-space is active at
   equality. In a disjunction include an equality when the other
   branch fails or is also at equality. At a double equality include
   both normals.
3. On the regular part of $\partial H$, where $H=\operatorname{conv} B$,
   take points of $B$ with outward unit normal in $O$ or $-O$ from
   the moving family. The subset at which a fixed test is active has
   surface area zero. Here regular means having a unique supporting
   unit normal.

For example the last two conditions hold if all fixed tests are
strict on these contacts. Condition 2 then follows by pointing
towards any point of the interior of $H$. We will only change normals
in a compact subset of $O$. The assumptions do not require that all
directions of width at most one have been used. Nor do they require
that the width is exactly one at every used direction.

## Support coordinates and the paired area measures

Choose an orthonormal chart with $J$ in the upper hemisphere, and write
$$
 N(q)=\frac{(q,1)}{w(q)},\qquad w(q)=\sqrt{1+|q|^2},\qquad q\in\mathbb R^2 .
$$
Identify $O,J,W$ with their chart coordinates when convenient. For
$z=(x,h)\in\mathbb R^2\times\mathbb R$ put
$$
 C(q)=\max_{z\in B}(h+q\cdot x),\qquad
 D(q)=\max_{z\in B}(-h-q\cdot x).
$$
Both are convex globally, and $C+D\le w$ on $W$. The two tests for
$q\in W$ say $h+q\cdot x\le C(q)$ and $-h-q\cdot x\le D(q)$.

On the upper regular contact surface of $B$ at $N(q)$, $q\in W\cap O$,
take the projected area $dx$. On the lower regular contact surface at
$-N(q)$ use the reflected horizontal coordinate $y=-x$ and projected
area $dy$. These measures are respectively the restrictions of ordinary
area in the two graph domains. Indeed the upper graph of $H$ is
single-valued at the upper contacts, and likewise after reflection
for the other graph. A point over the rim of the horizontal projection
also has a horizontal supporting normal, so it is excluded by regularity.
Let $\mu_C,\mu_D$ be the pushforwards to $q$. Surface area is obtained
by multiplying each measure by $w(q)$. All statements can be localized
to smaller charts. In particular a change of chart has the same positive
density multiplier on both sides at any one label.

**First variation.** There is a common measure $\mu_C=\mu_D=\mu$.
It is supported on $C+D=w$. Disintegrate the two projected area measures
over their normals and write $a(q),b(q)$ for the two conditional means
in the coordinates $x,y$. Then
$$
                    a(q)+b(q)=\nabla w(q) \quad\text{for }\mu
                    \text{-almost every }q.                 \tag{1}
$$
The mean physical point on the upper plane minus the mean physical
point on the lower plane is exactly $N(q)$. Indeed the vertical
component is $w(q)-q\cdot\nabla w(q)=1/w(q)$.

## Local changes preserve the material component

Here are details needed for both variations. Let $E$ be the closed
intersection of the old tests. Work inside a fixed large closed ball
containing $B$ well in its interior. Add this ball to the fixed tests
if needed. Let $K$ be the compact set of points of $B$ on either
support plane for the compact set of normals under consideration.
Choose these normals in $O$, with a little space around the support
of the changes. Write $E_j$ for the changed intersections. In the
applications the compact families of moving half-spaces converge
in the Hausdorff metric on their coefficients, and any disappearing
or new planes have limits among the two planes at the chosen normals.
We arrange that the changed traces work for connected subsets of $E_j$
sufficiently close to $B$.

Near each point of $K$ use the strictly inward direction of condition 2
as a vertical axis. In a small box there, $E$ and all late $E_j$ are
epigraphs of uniformly Lipschitz functions, with room above and below
their graphs. To check the assertion, a test strict at the point can
be ignored locally, using the strict branch of a disjunction. A strictly
failing companion stays failing. Each remaining tight branch has a
strictly positive inward slope, so it gives a lower height bound.
Take a minimum for two such alternatives and a supremum over tests.
The bounds can be made uniform by compactness of the test families.
Equivalently, a sequence of relevant equalities in shrinking boxes
would limit to an active branch at the center. A small top disk
satisfies all the tests strictly. At the bottom a moving supporting
plane is violated, also for the changed tests by convergence.
One can shrink the transverse box to ensure these assertions.
The functions converge uniformly, by testing a little above and
below the old graph. Under a uniformly $O(|t|)$ change in coefficients
with the same indices their height change is $O(|t|)$ as well. The
same descriptions apply to $H$ at its regular points with normal in
the moving family whenever a moving plane is active there, using
the local inward axis for the supporting half-space.

In a smaller neighborhood of $K$, $B$ coincides with $E$.
Indeed the local epigraph is connected to the contact, and missing
any point in a smaller box leaves positive volume missing by closedness
and the open strict side. Attaching the epigraph in a small closed
box preserves the trace and the diameter margin and would improve
the optimum. Use a finite cover of $K$.

For clarity, the following argument ensures that losses cannot be
multiplied by disconnecting large pieces of material. Take a continuous
field $X$ on a neighborhood of $B$ made by a partition of unity of the
local inward directions, cut off to zero away from the boxes and with
the cutoff equal to one on a neighborhood of $K$. Choose smaller
supports with compact closure in the boxes. Wherever this cutoff is
positive, the unscaled average of the inward directions improves every
branch which can become active in a sufficiently small neighborhood
of that point. This holds uniformly, including for the changed tests,
by the strict slopes on each of the finitely many closed supports.
Specifically a limit of relevant branches is active at the limiting
point if the point belongs to $E$, and each direction in a support
at that point improves that branch. In a disjunction a companion
strictly satisfied in the limit makes the test automatic. These same
facts show the following for a sufficiently small fixed $\epsilon>0$
and all late $j$.

* $z\mapsto z+\epsilon X(z)$ takes $B$ into $E_j$.
* For $z\in B\cap E_j$ the entire segment to the shifted point is
  in $E_j$.

For the first assertion the only points of $B$ lost from $E_j$ can
tend to $K$, where the cutoff is one. Shifting a small fixed distance
puts a neighborhood of $K$ strictly inside the old tests, hence inside
all late changed ones. For the second assertion compare at a hypothetical
first failure along segments with $\epsilon\downarrow0$ and $j\to\infty$.
One of the initially satisfied branches would have to worsen, contrary
to its strict inward slope before multiplication by the nonnegative
cutoff. Thus the image joins all retained points of $B$. In the small
boxes, the new epigraph also joins each nearby added point to an
unchanged strict top disk in $B$. Taking the component containing the
image in $E_j$ intersected with a sufficiently small **closed**
neighborhood of $B$ now gives a compact connected competitor. The
boxes and the shift can be chosen inside this neighborhood. All losses
are in any prescribed neighborhood of $K$ eventually, and the component
includes all local gains in smaller boxes covering $K$. Consequently
a strict net gain computed there is impossible. No regularity of the
material far from these contacts was used.

## Proof of the first variation

Take smooth $Y:O\to\mathbb R^2$ and $f:O\to\mathbb R$ with compact
support, continued by zero. Make the following changes to the moving
tests, indexed by $q\in W$:
$$
 q_t=q+tY(q),\qquad C_t(q)=C(q)+tf(q),\qquad
 D_t(q)=D(q)+w(q_t)-w(q)-tf(q).
$$
Their sum is at most $w(q_t)$. The individual constants on the right
are prescribed wall positions and need not be new support functions.
On the affected part of $S$ take the corresponding nearby rotation by
transporting the normal and preserving the angle in a smooth local
trivialization of the rotations over the cap. This is possible on
each sign of the cap by projecting a fixed transverse vector and
normalizing it. Use the identity off the changed region. On the
compact support the old planar gate is strict with a uniform margin.
Thus the new rotations keep a feasible gate on any sufficiently close
body, and the new full slabs hold on $E_t$. The original marks and
all other clauses are respected. The changed map is continuous on
$S$ by condition 1. This gives a relaxed passage, using the two
support translations and the full intervals over shared labels.
One can keep the original labels on the source $S$ throughout.
The fixed tests include the old planar gate even where it has ceased
to be necessary.

To compute the first variation, use a finite partition of unity
equal in sum to one near $K$, subordinate to the epigraph boxes.
Integrate each weighted volume difference along its inward lines.
At a point of the old graph with only strict moving tests in the
support of the change the derivative is zero. At an affected contact
all but a surface-null subset are regular for $H$ and have no fixed
active clause. Indeed the contacts lie on $\partial H$ where the
nonregular subset has surface area zero by local Lipschitz graphs
and differentiability almost everywhere, and condition 3 applies
to the regular subset. At such a point the active plane is unique.
The derivative of the height bound is the derivative of that plane's
height bound. This follows by comparison with the old maximizer and
with a sequence of new maximizers, whose limiting plane must be
active at the original point. The derivatives of the individual bounds
are continuous in their indices and the slopes in the box are bounded
away from zero. Dominated convergence applies by the uniform linear
bound on graph displacements. Surface-null exceptions also project
to null subsets of every box base.

For an upper plane the derivative of the volume per unit surface area
is $(f-x\cdot Y)/w$. Indeed the signed outward displacement along its
unit normal is this quantity to first order. In an epigraph box the
height change is divided by the scalar product with the box axis,
and projection of surface area cancels that factor. For a lower
plane use the reflected coordinate $y$ and the other displacement
$(\nabla w\cdot Y-f-y\cdot Y)/w$. Thus the derivative of the local
volume difference is
$$
       \int (f-x\cdot Y)\,dx+
       \int (\nabla w\cdot Y-f-y\cdot Y)\,dy ,                 \tag{2}
$$
where the fields are evaluated at the corresponding regular normals.
By the component argument neither sign of $t$ can produce positive
first-order gain. Taking $Y=0$ gives equality of the two projected
measures. Where $C+D<w$, one can instead increase both constants
by the same small nonnegative smooth bump and keep $q$ fixed.
The resulting first variation gives zero mass on this open set.
Finally take $f=0$ in (2) to obtain (1).

## Two geometric facts about the conditional samples

Write $U_q=\partial C(q)$ and $V_q=\partial D(q)$ for convex
subdifferentials. These are exactly the two projected faces of $H$,
using reflection on the second. This follows by taking the support
over the convex hull and comparing directional derivatives. In
particular $a(q)\in U_q$, $b(q)\in V_q$ almost everywhere, even if
the actual contact in $B$ occupies only part of a face.

Every used normal in the interior of the patch is approached by
other used normals. Indeed for any small closed disk in the patch,
retain in $S$ the lower rotations projecting into that disk up to sign.
They form a closed set missing the marks. Points over the open disk
are interior relative to $S$ by condition 1. Boundary bumping forces
each component meeting the open disk to reach its circle. Projection
gives the same assertion for $W$ in the disk.

At a label $q$ where (1) holds and $C+D=w$, for every $r\in W$
and $x\in U_q$, $y\in V_q$ one has
$$
 (x+y-\nabla w(q))\cdot(r-q)
 \le w(r)-w(q)-\nabla w(q)\cdot(r-q)
 \le \tfrac12|r-q|^2 .                                       \tag{3}
$$
The first inequality uses both supporting inequalities and $C+D\le w$
on $W$. The second uses $\nabla^2 w\le I$.
Choose any limiting unit secant $\tau$ based at $q$. The scalar
product of $x+y-\nabla w(q)$ with $\tau$ is nonpositive. For two
independent conditional samples its mean is zero, so the two samples
are each concentrated on a line perpendicular to $\tau$ through their
respective means. Equivalently set $y=b(q)$ and then $x=a(q)$
in (3) and use the means separately.

If either conditional distribution is not a point mass, choose a
unit vector $\nu$ perpendicular to $\tau$. Its projected face contains
the corresponding mean plus and minus $\epsilon\nu$ for some
$\epsilon>0$, by convexity and the mean property. Equation (3) gives
$$
           \epsilon\,|\nu\cdot(r-q)|\le |r-q|^2/2\quad(r\in W).
                                                                    \tag{4}
$$
Thus two opposite open disks of radius $\epsilon$ tangent at $q$
miss $W$. The set of all such points is covered by countably many
Lipschitz graphs. For example, group by a positive lower bound on
$\epsilon$, directions of $\nu$ within $1/10$ radian of vertical,
and countably many small squares of diameter below $\epsilon/10$.
For two points of such a group, (4) bounds their vertical difference
by $1/4$ of their distance. Projection onto the horizontal axis has
a Lipschitz inverse there.

We will also need a fact about **point masses in the conditional
distributions**. At almost every label at which the first conditional
distribution is a point mass, the whole projected convex face $U_q$
is a singleton. The second distribution has the corresponding property
for $V_q$.

Here is a proof including the possible case of positive measured area
on a family of segments. On the upper regular graph use the projected
contact samples for which the conditional law is a point mass and take
only the value $x=a(q)$. This loses zero area by disintegration and
selects at most one point per label. At a selected point with
$U_q$ nonsingleton, draw a nontrivial segment inside $U_q$ from that
point to another one. Its relative interior has a unique upper
supporting slope $q$. In fact any other supporting plane at an interior
point has equality along the full spatial segment, by linearity and
support, and therefore at the selected regular point. Thus segments
with different labels have disjoint projected relative interiors.

Such selected endpoints are area-null. To see this, work in countably
many rotated horizontal coordinates $(s,t)$, grouping the segments
so that they go upwards and $|ds/dt|\le 1$. Fix rational heights
$t_1<t_2$ and $\delta>0$ rational, and keep endpoints below
$t_1-\delta$ with segments going above $t_2$. These choices cover
all endpoints. Parametrize the relevant lines by their distinct
coordinates $s_1$ at level $t_1$. Their slopes $m=ds/dt$ are Lipschitz
functions of $s_1$, since order at levels $t_1-\delta/2$ and $t_2$
gives
$$
 |m(s_1)-m(s'_1)|\le
 \max(2/\delta,1/(t_2-t_1))\,|s_1-s'_1|.
$$
The endpoint set in the coordinates $(s_1,t)$ has at most one
point per $s_1$, hence is null by Fubini. The map back
$(s_1,t)\mapsto (s_1+(t-t_1)m(s_1),t)$ is Lipschitz on bounded sets.
For measurability one may choose the other endpoint by the first
rational direction in a countable dense list whose support on $U_q$
exceeds its value at $a(q)$, and maximize that direction on $U_q$,
breaking ties lexicographically. These are Borel choices by compactness
of the faces and the closed subgradient graph, or by measurable
selection followed by restriction to countably many compact sets of
continuity up to an area-null remainder. With the latter restriction
the projected endpoint graph is measurable by compactness, using
closed subsets satisfying the height and slope restrictions. This proves
the fact. It uses area in the sample domain and does not assume any
density in the space of labels.


### One nontrivial conditional distribution forces the other

Restrict to one graph group in (4), with horizontal and vertical
coordinates $s,t$. Suppose the first conditional distribution is a
point mass on a set of these labels. For any two such labels $q,r$,
monotonicity of both convex subgradients and (1) give
$$
 0\le (a(r)-a(q))\cdot(r-q)
       \le(\nabla w(r)-\nabla w(q))\cdot(r-q)\le |r-q|^2 .
$$
Since the group is a Lipschitz graph over $s$, this implies
$$
 |a(r)-a(q)|\le C_0\big(|r_s-q_s|+|a_t(r)-a_t(q)|\big)
$$
for a uniform constant $C_0$. The set of pairs $(q_s,a_t(q))$
is a graph of a measurable function on a subset of the line,
so has area zero. Its image under the Lipschitz map to $a(q)$
also has area zero. One can again first restrict to compact sets
of continuity of the conditional means, losing at most a
$\mu$-null set. The projected area giving those point masses is
therefore zero. The argument for the second distribution is the same.

## Where a two-dimensional part could occur

It remains to treat a set $L$ on which **both** distributions
are point masses. Up to a $\mu$-null set, both subdifferentials
are singletons, the two sampled points are regular for $H$, both
are in $B$, and all fixed tests are strict there. These assertions
use the endpoint argument above and condition 3. Restrict to a Borel
set of such labels where (1) holds and $C+D=w$.

For a finite convex function $u$ on the plane write
$\operatorname{MA}(u)(T)=|\partial u(T)|$ for its Alexandrov
Monge–Ampère measure, where the bars here denote planar area.
The projected contact measures are dominated by the corresponding
Monge–Ampère measures of $C,D$. For example every projected contact
sample with label in $T$ belongs to $\partial C(T)$. We use the
standard convex-function facts that these measures converge weakly
locally under local uniform convergence of convex functions, and that
convex functions have a second order Taylor expansion almost everywhere
(Alexandrov's differentiability theorem). For smooth convex functions
$$
 \det \nabla^2(C+D)\ \ge\ \det\nabla^2 C+\det\nabla^2 D
$$
by positivity of the mixed determinant. Applying this to mollifications
and passing to the limit gives the corresponding inequality of measures.
For Borel $T\subset L$ we obtain
$$
  2\mu(T)\le \operatorname{MA}(C+D)(T)
          =|\nabla w(T)|\le |T|.                                \tag{5}
$$
Indeed the subdifferential of the sum is the singleton $\nabla w(q)$
at these labels, and $\nabla w$ is 1-Lipschitz.

If $\mu(L)>0$, choose a Lebesgue density point $q_0\in L$ of $L$
where the density of $\mu|_L$ is positive and both convex functions
have second order expansions. Their Hessians there are positive
definite. To see this last assertion directly, a second order
expansion of a convex function $u$ with Hessian $A$ at $q_0$ implies
$$
 \partial u(B_r(q_0))\subset
 \nabla u(q_0)+ A B_r(0)+B_{o(r)}(0).
$$
Rescale the remainder on the ball of radius $2r$ and use the
subgradient inequalities at distances $\epsilon r$ in both signs of
each coordinate. The error after division by $r$ has limsup
$O(\epsilon)$ for every fixed $0<\epsilon<1$. A singular $A$ would
therefore give area $o(r^2)$, impossible for either face measure.
Also $\nabla^2 C+\nabla^2 D=\nabla^2 w$ at $q_0$, since $C+D-w$
vanishes on a density-one set there.

## The disk replacement

We use a finite change to show that such a $q_0$ cannot exist.
Put $l=q-q_0$ and
$$
 C_*(l)=C(q_0)+a(q_0)\cdot l+\tfrac12 l^T A l,\qquad
 D_*(l)=w(q_0+l)-C_*(l),\qquad A=\nabla^2 C(q_0).
$$
The two functions have the prescribed Taylor expansions up to
$o(|l|^2)$, and the sum equals $w$ exactly. For small $r>0$ remove
all moving tests at $|l|\le r$ and insert on the **whole circle**
$|l|=r$ the two planes with constants $C_*,D_*$. At the circle
itself also retain the old moving tests when present. In other
words the unchanged family is $W\setminus B_r(q_0)$, with the open
ball removed. These compact families converge to the old one in
coefficients. Duplicated old tests at the rim cost nothing extra.

**Reconnecting the trace.** Over each sign of this disk use the
normal and the free angle from the local trivialization. At each
retained source rotation of $S$ over the closed disk replace its
normal by every point of the circle at its original angle, using the
same sign. Elsewhere use just the source rotation. This is a compact
relation over $S$. At the rim the original rotation is among its
replacements, and the upper label cannot approach the affected
source points by condition 1. Each fiber is a singleton or a
circle. The graph is connected, since a separation would project
to a disjoint compact cover of $S$ by connectedness of the fibers.
Its image is a compact connected trace with the same marks. The
uniform strict gate margin and the new full widths give the lower
test at each new rotation. The unchanged rotations work as before.
This argument also covers parts of $S$ with no parametrization.
One may use the graph itself as the source for the two labels and
their connecting translations.

**A gain of order $r^4$.** Write $a=a(q_0)$, $b=b(q_0)$. In material
space the two physical contacts at $q_0$ are
$$
 u=(a,C(q_0)-q_0\cdot a),\qquad
 v=(-b,-D(q_0)+q_0\cdot b).
$$
They are distinct since $u-v=N(q_0)$. At $u$ all fixed tests are
strict, and no moving plane with a different normal is active since
$u$ is regular for $H$. Therefore in a small box around $u$ we
only have to impose the upper moving planes near $q_0$. This holds
for the changed tests as well. The lower box around $v$ works in
reflected coordinates. As in the component argument the old body
fills the local test intersections. These boxes can be chosen disjoint.
All losses from $B$ must occur there eventually, since their limiting
points must lie on one of the two singleton faces. The component
argument can be used with $K=\{u,v\}$ because all changed planes
converge to the two planes at $q_0$.

In the upper box, for all $|x-a|\le \alpha r$ with $\alpha>0$
small and fixed, every retained nearby plane satisfies
$$
 C(q_0+l)-(q_0+l)\cdot x
 \ge C(q_0)-q_0\cdot x+
             c|l|^2-|l|\,|x-a|
 \ge C(q_0)-q_0\cdot x+(c-\alpha)r^2 .
$$
Here $|l|\ge r$ and $c>0$ follows from positive definiteness.
Use the same $c$ decreased if necessary for the new circle planes,
and take $\alpha<c/2$. Farther planes have a uniform margin in
a small box. The old plane at $q_0$ had forbidden everything
strictly above $C(q_0)-q_0\cdot x$. Thus the upper box gains
at least $c_1 r^4$ for some $c_1>0$. The lower box permits the
same estimate using its own constants.

**The losses are $o(r^4)$.** Density one implies that every point
of $B_{3r}(q_0)$ lies at distance $o(r)$ from $W$, uniformly.
Otherwise a disk of radius comparable to $r$ in $B_{4r}(q_0)$
would miss $W$. Consider a lost point $(x,h)$ in the upper box
and a new circle plane $l$ that it violates. For $x\ne a$ choose
an old normal with
$$
      l'=2r\,(x-a)/|x-a|+o(r).
$$
Comparison of the old and new height bounds gives
$$
   (l'-l)\cdot(x-a)\le O(r^2).
$$
Consequently $|x-a|=O(r)$. Now choose an old normal with
$l''=l+o(r)$. Taylor expansion gives
$$
  C(q_0+l'')-(q_0+l'')\cdot x
     -\big(C_*(l)-(q_0+l)\cdot x\big)=o(r^2)
$$
uniformly for these samples. The entire lost vertical interval
has length at most $o(r^2)$ by taking a most restrictive new plane.
Its base area is $O(r^2)$. The identical argument applies to the
reflected lower box. Hence the total loss is $o(r^4)$, strictly
smaller than the gain for small $r$. This contradicts optimality
and proves $\mu(L)=0$.


## Consequences for the normal set

At $\mu$-almost every label both conditional distributions are
nontrivial. Equation (4) proves that $\mu$ is carried by countably
many Lipschitz graphs. The measure is nonatomic, since an atom would
place positive projected area on a single line by (3). The convex
faces at almost every such label are nondegenerate segments.
Indeed a convex face of dimension two has positive surface area,
and there are at most countably many such faces of a bounded convex
body. The sampled points on the segments have, almost everywhere,
strict fixed tests. Near each such point $H$ and $B$ coincide because
$H$ satisfies the moving supporting inequalities and the old epigraph
is filled. Thus the segments give actual straight material surface
pieces locally, even when fixed tests cut them farther away.

The measure is also absolutely continuous with respect to length
on the graphs. To see this on a graph group in (4), orient $\nu_q$
upwards. For two labels in the group each of $\nu_q,\nu_r$ makes
an angle $O(|q-r|)$ with the upward perpendicular to the joining
line by (4). Thus $q\mapsto\nu_q$ is Lipschitz there. The sample
segments project along $\nu_q$, since the two-sided support in
(4) comes from the conditional distribution on a line and the
convex face has dimension one. For a projected sample $x$ write
$x=a(q)+d\nu_q$. The set of such pairs $(q_s,x_t)$ over a
length-null set of labels has planar area zero. Their map to $x$
is Lipschitz on bounded sets. In fact, for $q,r$ in the group,
the difference of $a(q)$ and $a(r)$ in the direction of the
joining line is $O(|q-r|)$ by monotonicity and (1). The differences
added along the two unit normals have the same bound in that
direction by (4) and boundedness of the faces. Resolving along the
joining line and the vertical direction now gives
$$
              |x-x'|\le C_2(|q_s-r_s|+|x_t-x'_t|).
$$
For $q=r$ use the direction of the segment itself. Consequently the
projected samples have area zero. This proves the assertion for
both measures.

Let $F$ be a nondegenerate continuum in the normal set approached
by connected compact sets $F_j\subset W$ in the Hausdorff metric,
with the $F_j$ eventually disjoint from $F$ locally on an open
patch of $F$ in $O$. Then $\mu$ gives that patch measure zero.
Indeed the
[two-disk argument](CENTERED_SLABS.md#the-measure-of-projections-to-an-accumulating-continuum)
applies directly in the plane to (4). In a small square with a
common lower bound on both radii and a common choice of vertical,
two outside points of a triple would confine the late continua
near the middle point. There are at most countably many such
points in the patch, and there are no atoms. This also proves the
claim for an accumulating patch by a countable cover.

The conclusion restricts **area**. A zero-area continuum could still be the
limit of an infinite family of loaded curves. Moreover a tight
planar gate or a change of label at a used rotation need not
satisfy the local assumptions. The disk replacement and the
contact measure do not settle ordinary attainment.

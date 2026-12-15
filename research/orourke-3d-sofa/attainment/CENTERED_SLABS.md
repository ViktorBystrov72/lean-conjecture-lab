# Accumulation of large components for stationary centered slabs

The [volume variation](FORCES.md) gives a pressure condition on a
relaxed maximizer. This note treats a case where stationarity alone
rules out an accumulation of long components. The hypotheses are local
in the space of slab normals. The argument uses both the moving normals
and the contribution of an entire surface patch. A balance at a single
rotation would not suffice.

## A statement on the unit sphere

Let $W\subset\mathbb S^2$ be closed and let
$$
        m(u)=\max_{p\in W}u\cdot p\ge c>0 .
$$
Write $\pi(u)$ for a nearest point in $W$ in spherical distance.
It is unique almost everywhere for surface area $d\sigma$. Indeed
$m$ is Lipschitz and at every point of differentiability all maximizing
vectors have the same tangential projection and the same scalar product
with $u$. One can take a Borel choice, or define $\pi$ arbitrarily on
the null exceptional set using completed area measure.

Suppose on an open set $O\subset\mathbb S^2$ that
$$
    \int m(u)^{-4}u\cdot Y(\pi(u))\,d\sigma(u)=0 \tag{1}
$$
for every continuous tangent field supported in $O$. This also holds
for bounded Borel tangent fields vanishing off $O$ by uniqueness of
vector measures tested against continuous functions of compact support.
It is enough to test smooth fields, by approximation.

**Theorem.** Each connected component of $W$ is locally connected
at its points in $O$. More explicitly there is no nondegenerate
Hausdorff limit $F$ of
compact connected parts $F_j$ of $W$ with the following local
property on any open patch of $F$ in $O$. In a neighborhood of each
point of the patch the $F_j$ are eventually disjoint from $F$ and
cannot be joined to $F$ by a connected subset of $W$ in that
neighborhood. In particular, if (1) holds everywhere, every component
is path connected and at any positive scale just finitely many
components have diameter exceeding that scale.

The particular power in (1) is useful for the volume application. It
is the derivative of a function of nearest distance, and its boundedness
near $W$ and positivity are the important properties in the proof.

## The measure of projections to an accumulating continuum

Discard the samples $u\in W$, whose integrands in (1) vanish by
tangency. Write
$$
         \nu=\pi_\#(\mathbf 1_{\{u\notin W\}}m^{-4}d\sigma).
$$
Under the local accumulation property above,
$$
                        \nu(F\cap O')=0 \tag{2}
$$
on a sufficiently small open neighborhood $O'$ of any point of the
patch. To see this, disintegrate the restricted finite measure
$\mathbf 1_{\{u\notin W\}}m^{-4}d\sigma$
over $\pi$, using regular conditional probabilities on compact metric
spaces. At $\nu$-almost every $p\in O$ the conditional mean of
$u-(u\cdot p)p$ is zero by (1), and $p$ maximizes $u\cdot q$ over
$q\in W$ for almost every conditional sample.

At any $p\in F\cap O'$ take one unit limiting secant $a$ of $F$ based
at $p$. It exists because a nondegenerate continuum has no isolated
point. Every $u$ for which $p$ is nearest satisfies $u\cdot a\le0$,
by comparison with that secant sequence. At points having the
conditional property just proved, almost every conditional sample
therefore has $u\cdot a=0$. The tangential projections of these
samples all lie in a single line. Since $m>0$ and $u=p$ is excluded,
there are samples on both sides along the line having $p$ as a
nearest point. Hence two open spherical disks of positive radius
tangent at $p$ from opposite sides miss $W$. The radii can be decreased
to a common radius.

There are at most countably many points of this kind in $F\cap O'$.
Here are details. Work in small planar stereographic charts inside
$O'$ so the two tangent disks can be taken to be ordinary equal
Euclidean disks of some radius $r>0$, tangent from opposite sides
along a direction within $1/10$ radian of the vertical. Shrink the
disks and use countably many lower bounds for $r$, charts, and choices
of vertical. For a fixed common radius and choice of vertical take a
square of side $r/100$ well inside the chart, centered at a point
of interest. It suffices to consider points in its concentric
half-sized square. Use a countable cover by such squares.

At any such point $p$ the vertical line through it meets $W$ in
the square only at $p$. Moreover the top and bottom edges of the
square miss $W$. Indeed for a displacement $(X,Y)$ to either
horizontal edge we have $|Y|\ge r/400$, $|X|\le r/100$ and
$|(X,Y)|^2\le2(r/100)^2$. Its absolute projection on the line of
centers is at least $|Y|\cos(1/10)-|X|\sin(1/10)$, greater than
$|(X,Y)|^2/(2r)$. Thus it belongs to one of the open disks.
The vertical-line claim follows by the same comparison with $X=0$.

Three such points in the smaller square are impossible. Their
horizontal coordinates are distinct. The two outside vertical
lines and the top and bottom edges enclose the middle point in a
rectangle whose boundary the late $F_j$ avoid. The only possible
boundary points of $W$ there are the two outside points of $F$.
Yet $F_j$ comes arbitrarily close to the middle point and also
to a point of $F$ outside the rectangle. For the last assertion
take all squares smaller than a fixed fraction of the diameter of
$F$ in the spherical metric. This contradicts connectedness.
Each square therefore contributes at most two points.

At an atom of the restricted projection measure on this countable set
the conditional sample would be concentrated on the great circle
$u\cdot a=0$, which has zero area. Thus no such point is an atom.
This proves (2) without any area assumption on $F$.

## A local estimate for a region with no force across its boundary

We prove a fact used to exploit (2). Let $G$ be a connected open
subset of $O$. Let $F$ be relatively closed in $G$, contained in
$W$ and null for the restricted $\nu$. Let $\Omega$ be any connected
component of $G\setminus F$. Put $U=\Omega\setminus W$.
Then
$$
          U=\varnothing\qquad\text{or}\qquad
          U\ \text{is dense in }G. \tag{3}
$$
In particular, if $G\setminus F$ has two or more components then
$G\subset W$. Also the case $F=\varnothing$ says that a stationary
set cannot contain an open region and leave a hole elsewhere in
the same connected chart.

Suppose $U$ is nonempty and not dense. There is a closed disk
compactly contained in $G$, with interior disjoint from $U$ and
touching $\partial U$ at some point $o\in G$. Indeed take centers
in $G\setminus\overline U$ approaching its relative boundary in $G$,
with radius their distance to $\overline U$.
Use gnomonic coordinates $(x,y)$ centered at $o$ with upward normal
to the tangent line of that disk. In these coordinates write
$$
    u=(x,y,1)/\sqrt{1+x^2+y^2}.
$$
For some $C>0$, all points of $\overline U$ near $o$ satisfy
$y\ge-Cx^2$. All of $\partial U$ in this neighborhood lies in $W$,
since the components of $G\setminus F$ are open and relatively closed
there. Write $\ell(u)=\operatorname{dist}_{\mathbb S^2}(u,W)$.
On $U$ near $o$,
$$
            \ell(u)\le C_1(y+Cx^2).
$$
Indeed going vertically down to just below that parabola exits $U$
and crosses its boundary. The chart and its inverse have bounded
derivatives on a fixed small closed neighborhood.

Fix $B>C+1$ and put $f=y+Bx^2$. In that neighborhood let
$D_t=U\cap\{f<t\}$ for small $t>0$. The cut is local, ignoring any
other portions of $U$ outside the neighborhood. As $f\ge(B-C)x^2$
on $\overline U$, these sets have closure strictly inside the chart,
$|x|=O(\sqrt t)$, $|y|=O(t)$ and $\ell=O(t)$. Define
$$
  \Phi(u)=\tfrac13(m(u)^{-3}-1),\qquad
  H(t)=\int_{D_t}\Phi\,d\sigma .
$$
On the chart $\Phi$ is comparable to $\ell^2$, with fixed positive
comparison constants, by $m=\cos\ell$ and $m\ge c$. We have
$$
             0<H(t)\le C_2 t^{7/2} \tag{4}
$$
for every sufficiently small positive $t$. The strict lower bound
holds because $o\in\overline U$ and $U$ is open.

Use the Killing field $K(u)=(0,u_3,-u_2)$, which has zero surface
divergence. At differentiability points of the support,
$$
 \partial_K\Phi(u)=m(u)^{-4}\,u\cdot K(\pi(u)),\qquad
 \partial_K f=1+y^2+2Bx^2y\ge1/2
$$
in a small enough chart. Here $Kx=xy$ and $Ky=1+y^2$. For
$0<s\le t$ let $\eta_s(u)=-(s-f(u))_+$ inside $U$ in the chart
and zero elsewhere. At a **label** $p$ use
$\eta_s^*(p)=-(s-f(p))_+$ inside $\Omega$ in the chart and zero
elsewhere. Insert a fixed smooth cutoff in both functions, equal
to one near $o$ and zero outside the coordinate neighborhood.
It has no effect on $U$ for these levels. At labels in $\Omega$
which receive nonzero contributions the same holds, because a
nontrivial shortest arc from a label to its sample immediately
enters $U$. In fact its interior misses $W$ and its initial part
lies in $\Omega$.

The function $\mathbf1_U\Phi$ is locally Lipschitz, by vanishing
on $\partial U$ inside $G$. Integration by parts and (1), using
the Borel field $\eta_s^*K$, give
$$
 \frac12 H(s)\ \le\
 \int_{D_s}\Phi\,\partial_K f\,d\sigma
 =\int_{u\notin W}m(u)^{-4}u\cdot K(\pi(u))
       \big(\eta_s^*(\pi(u))-\eta_s(u)\big)\,d\sigma(u). \tag{5}
$$
The integration by parts uses the ordinary continuous cutoff
$-(s-f)_+$ times the smooth chart cutoff against $\mathbf1_U\Phi$.
Thus no boundary regularity of $U$ is needed.

### Only short nearly horizontal arcs contribute positively

Consider a positive integrand on the right of (5), with
$p=\pi(u)$, outside a null set. If the sample cutoff is nonzero,
$u\in D_s$, so $\ell(u)=O(t)$ and $p$ is nearby. The segment up
to the label stays in $U$ except at its end. Its endpoint lies in
$\Omega$ because labels in $F$ carry no restricted mass.

If only the label cutoff is nonzero, $p\in\overline U$ is in the
same small cap, and $u\cdot K(p)<0$. In this case too the arc
length is $O(t)$. Indeed for a point $z$ along the initial arc at
spherical distance $r$ from $p$, one has $\ell(z)=r$ by nearest
projection. Its $y$ coordinate is at most $y_p$, since the
gnomonic arc is a line with initially negative vertical velocity.
As long as it stays in the fixed small chart it lies in $U$.
Thus $r\le C_3(t+r^2)$ from the parabola estimate and
$|x_z|\le |x_p|+O(r)$. Applying this first up to a fixed small
radius with $C_3 r\le1/2$ proves the claim and keeps the whole
arc in the chart.

Both cutoffs can now be evaluated by the same scalar function of
$f$. In these coordinates
$$
         u\cdot K(p)=u_3p_3(y_u-y_p).
$$
Since $a\mapsto-(s-a)_+$ is nondecreasing and 1-Lipschitz,
a positive term in (5) requires
$$
  |y_u-y_p|\le B|x_u+x_p|\,|x_u-x_p|
                    \le C_4\sqrt t\,\ell(u).
$$
The difference of cutoffs is bounded by $C_5\sqrt t\,\ell(u)$.
In particular each positive integrand is at most $C_6t\Phi(u)$.
Along that entire arc, measured from the label, $f$ can change
by at most $C_7\sqrt t$ times the distance traveled, by the line
property and bounded coordinate distortion.

### Closing the estimate at a slightly larger level

There is a fixed constant $A$ such that, if
$$
              \delta=A\,t^{1/4}H(t)^{1/4},\qquad s=t-\delta ,
$$
every positive contribution in (5) comes from $u\in D_t$ up to
null sets. By (4), $\delta=O(t^{9/8})$, so $s>0$ for small $t$.
Otherwise $f(p)<s$ and $f(u)\ge t$. On the arc take the point
$z$ at distance
$$
              r=\delta/(2C_7\sqrt t)
$$
from $p$. This is less than the length of the arc, and $f(z)\le
t-\delta/2$. A spherical disk about $z$ of radius $c_0\delta$,
for a fixed small $c_0>0$, lies in $D_t$ and has $\ell\ge r/2$.
Indeed $f$ has bounded derivative, $\ell(z)=r$, and the disk
cannot leave $U$ without meeting $W$. Its area is bounded below by
a fixed positive multiple of $\delta^2$. Hence for a constant
$c_1>0$ independent of $A,t$,
$$
          H(t)\ge c_1\delta^2 r^2
             =\frac{c_1 A^4}{4C_7^2}H(t).
$$
Choose $A$ large enough to contradict (4).

By (5) this gives
$$
      H\big(t-A t^{1/4} H(t)^{1/4}\big)\le 2C_6 t H(t). \tag{6}
$$
Start at a sufficiently small $t_0$ and iterate the argument of
$H$ on the left. The values of $H$ decrease by a factor at most
$1/16$ at every step. The total decrement of the parameters is
at most $2A t_0^{1/4} H(t_0)^{1/4}=O(t_0^{9/8})<t_0/2$.
This implies $H(t_0/2)=0$ by monotonicity, contrary to (4).
We have proved (3).

## Completing the topological argument

On the supposed accumulation patch, every point of $F$ is approached
by points outside $W$. Indeed a small disk in $W$ would join nearby
points of $F_j$ to $F$. Choose a nondegenerate compact connected
subset $C$ of $F$ well inside $O'$, by the usual boundary bumping
argument. In a planar chart choose an axis along a diameter of $C$.
Choose an open rectangle $G$ whose two vertical sides meet $C$ at
the extreme horizontal coordinates and whose horizontal sides miss
$C$. Work with $C$ so small and so far from the chart boundary that
the rectangle has closure in $O'$. Both a top strip and a bottom
strip in $G$ miss $C$. Each contains a point outside $F$ since
$F$ has empty interior there.

Those points belong to different components of $G\setminus F$.
Otherwise a path in that open set would connect them. Extend in
the two strips to the top and bottom sides, missing $C$ along
the extensions. A curve crossing a rectangle from top to bottom
must meet a compact connected set crossing it from left to right.
For instance, if disjoint, replace the curve in the complement by
a simple polygonal crosscut using compactness and loop removal,
then use Jordan separation. This also works for a continuum which
is not a path.

Now (2) and (3) imply $G\subset W$, contrary to the accumulation
property at points of $C$ in $G$. This rules out the claimed
Hausdorff limit. To apply this locally one intersects the set with
a sufficiently small closed chart
disk about the point in $O$ in which its component fails to be a
neighborhood. Take points tending to the center in distinct other
components. For this argument an arbitrary compact $W$ need not be
connected, so it is important to specify when the approximating
components have diameter bounded away from zero.

### Distinguishing small isolated pieces from large components

The argument so far directly gives the following conclusions.

1. Every connected component of $W$ is locally connected at its
   points in $O$. For the disk construction use that component in
   place of $W$. Now every approximating component of the intersection
   reaches the boundary circle. A connected subset of $W$ meeting
   the original component lies in it. The nondegenerate Hausdorff
   limit argument therefore applies.
2. When $O=\mathbb S^2$, only finitely many components have diameter
   above any fixed positive threshold. Otherwise their nondegenerate
   Hausdorff limit is in one component of $W$ and we can discard
   that one component from the sequence.
3. When $O$ is local, for each compact disk inside it the same finite
   large-component conclusion holds for components of $W$ in the
   disk whose limit has a nondegenerate part inside the disk.

These are the regularity properties needed for the single-label
argument. They do not, by themselves, rule out a sequence of isolated
points tending to a point of $W$. For local connectedness of the whole
space one would need an additional argument excluding such sequences.
Each compact connected component in the global case is path connected
by Hahn–Mazurkiewicz.

## Relation to the sofa

Here is one local application with hypotheses on the actual contacts.
The center condition and the absence of other active walls are extra
assumptions. Use the lower label for definiteness. Its always present
slab has material unit normal $R^Te_z$.

Let $B$ be a relaxed maximizer with a marked rotation trace. Write
$$
       W=\{p\in\mathbb S^2:\operatorname{width}_B(p)\le1\}.
$$
Consider a small cap $O_0$ disjoint from its antipode and put
$W_0=W\cap(\overline{O_0}\cup(-\overline{O_0}))$. Assume that,
after choosing one material origin,

1. $|p\cdot z|\le1/2$ for all $p\in W_0,z\in B$.
2. At normals of $W$ in a smaller open cap $O$ compactly inside
   $O_0$ the width is exactly one. For each lower rotation on the
   trace whose slab normal belongs to $O\cup(-O)$, the planar
   gate test is strict on $B$, the rotation has only this label
   and it is neither endpoint mark.
3. Retain the full normalized placements for the trace, with the
   lower slabs in $W_0$ centered as in item 1. Consider all the
   other individual wall clauses, including the endpoint widths.
   No point $z\in B$ with $|p\cdot z|=1/2$ for some $p\in W\cap O$
   is tight in these other clauses or a limit of tightness there.
   More precisely, the remaining closed family of tests is strictly
   satisfied at each such point. Take the closure of the remaining
   tests after deleting the specified slab constraints. In a planar
   gate this requires strict satisfaction of at least one alternative.
   All constraints here use the fixed support positions of $B$.

For item 3 one can keep the positions on the two labels separately.
At a switch it suffices to keep the two full transverse widths.
Use only the outer and gate walls needed for each label, since the
height bound is strict by the diameter estimate.

Under these conditions (1) holds on $O$ with $W_0$ in place of $W$,
using a harmless floor for $m$ away from the patch. In particular
the component and accumulation conclusions apply to $W$ locally
in $O$.

To prove this, take $L>1$ so large that $B$ is in the open ball
of radius $L$. Use the convex set
$$
      P=\{z:|z|\le L,\quad p\cdot z\le1/2\ (p\in W_0)\}.
$$
By item 2 and symmetry each face with normal $p\in W\cap(O\cup(-O))$
at height $1/2$ meets $B$. In fact **the whole face belongs to $B$**.
For a point of the face in $B$, item 3 gives a neighborhood in which
$P$ satisfies every remaining clause. A small closed ball there
intersected with $P$ is convex and attaches to $B$. Their union
satisfies all the original label tests and marked tests. Its diameter
remains less than $M$ for a small ball, so it has a relaxed passage.
No point of this ball in $P$ can be missing from $B$ in the open
ball. A missing point would, by closedness and the nonempty interior
of $P$, give an increase of positive volume. Thus the face intersects
$B$ in a relatively open and closed nonempty subset of a convex face.
This proves the assertion as well as local equality $B=P$ near those
faces. They are disjoint from the bounding sphere of radius $L$.

Take a smooth tangent field compactly supported in $O$, extended
oddly to $-O$, and zero elsewhere. Move all the normals of $W_0$
by $p_t=(p+tY(p))/|p+tY(p)|$ to define $P_t$. On rotations of
the lower label affected by this change, change the rotation
continuously by the shortest rotation between the old and new
material normals, acting on the right with the appropriate inverse.
Use the identity elsewhere. This agrees at common rotations and
depends continuously on the compact trace. The changed rotations
can keep the new slab and their gate stays feasible by the uniform
margin in item 2 on the compact support. The rotations outside the
support may retain their old individual walls. Every lower slab in
the selected family is imposed by $P_t$, also when unchanged.

Here are details on the body change, including connectivity.
Write $m(u)=\max_{p\in W_0}u\cdot p$ and use
$\widehat m=\max(m,1/(2L))$, so $P$ has positive continuous radial
function $r=(2\widehat m)^{-1}$. The new functions $r_t$ converge
uniformly to $r$. Any limit of outer radial points $r(u)u$ along
directions where $r_t(u)\ne r(u)$ has an active normal in the
closed support of the field. This follows by passing to a limit of
a moved maximizing normal before or after the change. These faces
form a compact set. Near it $B=P$ and the remaining clauses have
uniform slack by item 3. Choose a small $a>0$ such that every
changed radial interval $[r(u)-a,r(u)+a]u$ is in that neighborhood
for all sufficiently small $|t|$, with $a<\min r$. On each such
ray use the increasing piecewise linear homeomorphism fixing the
two ends of that interval, sending $r(u)$ to $r_t(u)$ and equal to
the identity outside. This defines a homeomorphism of material
space, since the same formulas act trivially on unchanged rays.
It takes $B$ to a compact connected set in $P_t$. The volume change
is exactly $|P_t|-|P|$ by the radial description. All the tests
above hold, so this gives a relaxed passage.

Finally
$$
               |P_t|=\frac1{24}\int\widehat m_t(u)^{-3}\,d\sigma(u).
$$
At a sample with a nearest normal in the support of the field the
floor is strictly inactive by the face assertion. Elsewhere the
first derivative of $\widehat m_t$ vanishes almost everywhere,
by compactness of maximizing indices, including the constant floor.
Where it can be nonzero it is $u\cdot Y(\pi(u))$ by uniqueness
of the nearest normal almost everywhere with $m>0$. Difference
quotients are uniformly bounded because of the floor. For both
signs of $t$ optimality gives (1) for the odd extensions, hence
for the original tests by symmetry. The proof of the spherical
theorem only needs the samples with projection in the cap to have
$m$ bounded away from zero, and the ordinary nearest-point formula
near the part of $W$ being tested. Both conditions hold. One
can equivalently use the floor and omit all samples where $m$
is at or below that floor from the projected measure. The two
normal sets $W,W_0$ agree locally throughout $O$.

### Eliminating the small components in this application

Here the trace supplies additional information. Every $p\in W\cap O$
must occur, up to sign, as an actual lower slab normal in the trace.
Indeed $p/2$ lies on the corresponding face of $P$, hence belongs to
$B$. No other normal of the centered slabs can give equality there
except $p$ up to sign. All remaining clauses are strict there by
item 3. If the normal were missing from the actual lower slabs, the
compact family of original requirements would therefore have a common
positive margin at $p/2$. A small ball attached there would strictly
increase the volume and preserve passage, which is impossible.

Choose any small closed disk $J$ inside $O$ and a point $p$ of $W$
in its interior. In $S$ keep the lower rotations with slab normal in
$J\cup(-J)$. This is a closed subset missing the marks. Any point
with normal in the interior of either disk is in the relative interior
of this subset in $S$, since the other label is closed and absent
there by item 2. By boundary bumping the component of every retained
rotation reaches a boundary circle. Projection, with the appropriate
fixed sign, now shows that **every** component of $W\cap J$ reaches
the boundary of $J$. In particular a sequence of distinct components
approaching $p$ would have a nondegenerate Hausdorff limit through
$p$, excluded by the spherical theorem. Consequently the component
of $p$ in $W\cap J$ is a neighborhood of $p$ in $W$.

This proves local connectedness in the full normal space on the patch.
There is also local path connectedness. Components of $W\cap J$
are locally connected in the interior of $J$ by the same disk
argument. Equivalently, $W\cap O$ is a locally compact locally
connected metric space, hence locally path connected. One elementary
way to see the last assertion is to work in a connected relatively
open set with compact closure in the patch. Join two points by a
finite overlapping chain of connected open sets of diameter below
$1/2$ with closures in that set. Such chains exist by connectedness,
since the chain classes are open. Assign successive subintervals of
$[0,1]$ to that chain and pick meeting points as intermediate values.
Refine within each link, halving the diameter bound at each stage
and using at least two subintervals by repetition if needed.
Nested compact closures specify limiting values. Adjacent intervals
at any one level share a value and have small image diameter, which
gives continuity. Finally, near a rotation of this patch with a
strict gate the lower label is locally a product of $W$ with an open
interval of free angle. Thus it too has local paths.

The general two-turn problem includes variable slab centers, wall
contacts other than the full slab, and transfers between labels.
Neither the local stationarity formula (1) nor the spherical theorem
establishes ordinary attainment in that setting.

## Scope of the formal check

[CapEstimate.lean](CapEstimate.lean) verifies three scalar steps of the
local estimate. The lemma `positive_bound` bounds the unfavorable
cutoff product by the square of the horizontal error. The lemma
`no_escape` gives the contradiction from the disk lower bound with
$R=C_7\sqrt t$, absorbing constants into $A$ and $c$. The theorem
`extinction` verifies the iteration for $F=H^{1/4}$ and a uniform
upper bound $D=A t_0^{1/4}$ on the step coefficient. The spherical
geometry, existence of the disk, stationarity identity and application
to the sofa are written arguments.

Run from the repository root with the pinned toolchain.

```sh
d=research/orourke-3d-sofa/attainment
mkdir -p .lake/build/lib/lean
lake env lean -DwarningAsError=true -R "$d" -o .lake/build/lib/lean/CapEstimate.olean "$d/CapEstimate.lean"
tmp=$(mktemp -d)
lake env leanexport CapEstimate -- OrourkeSofa.Cap.positive_bound OrourkeSofa.Cap.no_escape OrourkeSofa.Cap.extinction > "$tmp/cap.ndjson"
bin=$(lean --print-prefix)/bin
"$bin/leanchecker" --from-export "$tmp/cap.ndjson"
"$bin/lean4lean" --import "$tmp/cap.ndjson"
```

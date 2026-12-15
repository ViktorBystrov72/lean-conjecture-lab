# Accumulating rotation components force a balance of at most three clauses

This result addresses the [single-label alternative](LOCAL_GEOMETRY.md#first-alternative-one-label).
It applies to a compact material body $B$ with either one of the two
rotation tests. The body need not maximize volume. Use lower-turn
coordinates. For the upper turn use the fixed proper change of axes
$(x,y,z)\mapsto(-z,-y,-x)$ and ignore translations.

## The statement

A clause is one slab test, or a gate at one material point with **both**
outer witnesses chosen at the respective extrema. The tests are
$$
     z_r-z_p\le1,\qquad
     x_r-x_p\le1\ \lor\ y_p-y_s\le1 .
$$
A clause is active when its minimum difference is one. A slab clause
or a gate with just one tight difference contributes the angular
gradient of the tight branch. A tied gate contributes **one arbitrary
point of the closed segment between its two gradients**. Call the
resulting vectors clause vectors. The choices at a tie do not assert
that both inequalities are necessary for the gate.

Let $T$ be the closed set of allowed rotations for this turn. Say that
$T$ is regular here if every connected component is path connected
and only finitely many components have diameter greater than any
prescribed positive number.

**Theorem.** If $T$ is not regular it contains a nondegenerate continuum
of rotations at each of which zero is a convex combination of at most
**three clause vectors**. The following finer conclusions hold in the
local analysis.

* On a patch of the limiting continuum with no Lipschitz graph
  subarc open in that continuum, two clause vectors suffice.
* On a relatively open Lipschitz graph arc in the limit the following
  holds at almost every point in the graph coordinate. Write $v$ for
  the angular tangent. All three vectors can be chosen perpendicular
  to $v$. If two do not suffice, there must be a tie with **both**
  derivatives along $v$ zero and $v$ must be parallel to a coordinate
  axis. In fact a limiting direction of approach
  $d$ independent of $v$ can be chosen so that one of those two
  gradients is positive on $d$ and the other is nonpositive there.

An ordinary four-branch balance follows just by separating angular
gradients in three dimensions. Reducing the number of clauses and
handling the ties requires more information. The proof below first
describes a special feature of the two rows meeting at an edge.

## A calculation on projected gradients

Normalize the two outer walls to $x=1,y=0$. At a tied gate the material
point in these coordinates is $(0,1,z)$ and the two outer witnesses are
$(1,y_r,z_r)$ and $(x_s,0,z_s)$. For **left** angular velocities the
two gradients are
$$
       g(z)=(0,u-z,c),\qquad h(z)=(b-z,0,e),
       \qquad u=z_r,\ c=1-y_r,\ b=z_s,\ e=-x_s . \tag{1}
$$
Indeed the derivative of the row $e_i\cdot D$ is represented by
$D\times e_i$ for the rotated difference $D$.

Let $P$ be a plane through zero, $w=(w_1,w_2,w_3)$ its unit normal
and $\pi$ orthogonal projection onto $P$. Consider the following
compact data at one rotation.

* There are single vectors parallel to $w$.
* There are pairs of the form (1) such that $0\in[\pi g,\pi h]$.
  All pairs use the same projected outer data, meaning that
  $\pi(0,u,c)$ and $\pi(b,0,e)$ are fixed. The respective sets
  of allowed outer data are independent, and all combinations are
  included at each retained $z$.

Either collection can be empty. Call the single vectors and the points
of $[g,h]\cap P^\perp$ the **normal vectors** of these data.

**Projected gradient lemma.** Suppose no normal vector is zero and the
normal vectors all point to the same side, with the empty case allowed.
There is a velocity $Y$ strictly decreasing all singles and both
members of every pair, with the following possible exception. When
$w$ is parallel to $e_x$ or $e_y$, one can take $Y$ along that axis,
strictly decreasing all singles and the branch of each pair in the
other row, while preserving the first row of the pair concerned
with that axis exactly under left rotation. In all cases every normal
vector has negative pairing with $Y$.

**Proof.** Choose the sign of $w$ to put all normal vectors on its
positive ray. For $w$ along $e_x$, the vector $g$ has zero component
on that axis. A convex combination on the positive ray must therefore
use $h$ and $h\cdot w>0$. Take $Y=-w$. This fixes the $x$ row exactly.
The $e_y$ case interchanges the rows.

Otherwise, with any common representative of the projected data, use
$$
 D(z)=w\cdot(g(z)\times h(z))
 =w_1 e(u-z)+w_2 c(b-z)-w_3(u-z)(b-z). \tag{2}
$$
Every retained $z$ is a root. Replacing either representative by one
with the same projection leaves the determinant unchanged.

If $D$ is not identically zero there are at most two heights.
At any one of them the two projections span at most a line.
Nonzero projection lines at different heights are distinct. Otherwise
a nonzero vector of $P$ perpendicular to their common line annihilates
$g$ and $h$ at both heights for the common representative. Subtraction
makes that vector vertical. Then $w_3=c=e=0$, contradicting (2).
Suppose zero were a convex combination of the raw single vectors and
members of pairs. Project it onto $P$. Independence of the at most two
different lines means each height contributes zero projection separately.
At each height with positive total weight its normalized contribution is
a convex average of normal vectors. Indeed the total proportions on
$g,h$ already cancel their projections, which are fixed at that height.
Pair the two conditional distributions of the outer witnesses by their
product, using the same proportions for each pair. This also works
when one proportion is zero by using any witness for the unused part.
All contributions, including the singles, now point to the positive
side. This is impossible. Compact convex separation gives $Y$.

If $D$ is identically zero then $w_3=0$ and both $w_1,w_2$ are nonzero
by the axis cases. The projection is injective on each row plane, so
the representatives are unique. If $c,e$ are not both zero, (2) gives
$w_1e+w_2c=0$, $ce\ne0$ and $u=b$. The vertical components must have
opposite signs for the segment to meet the horizontal normal line.
Thus $w_1,w_2$ have the same sign. Consequently $g\cdot w$ and
$h\cdot w$ have the same sign, and are positive by the hypothesis
on the segment. If $c=e=0$, project on $(-w_2,w_1,0)$.
The opposite-sign condition is
$w_1 w_2 (u-z)(b-z)\ge0$. Equality would make one gradient zero.
Again $g\cdot w$ and $h\cdot w$ have the same positive sign.
Take $Y=-w$. When there are no pairs, the conclusion follows from
the singles alone. This proves the lemma.

## Where the accumulation takes place

For either failure of regularity, take connected compact sets
$F_j\subset T$ with a nondegenerate connected Hausdorff limit $F$
and a nonempty relatively open patch of $F$ in a rotation chart.
In the patch no sufficiently late $F_j$ can be joined to $F$ in
$T$ by paths confined to the chart neighborhood. Here are the precise
choices, as in the [component argument](LOCAL_GEOMETRY.md#why-the-lemma-applies-to-a-label).

For infinitely many components of diameter bounded below take a
Hausdorff convergent subsequence of distinct such components, omitting
the component of the limit. Otherwise take a component $H$ which is
not path connected. It is not locally connected. There is a closed
chart ball for which distinct components $F_j$ of its intersection
with $H$ approach the center from outside its component, and meet
the sphere. Pass to a Hausdorff limit, which contains the center and
lies in the component of the center in that intersection. Use the
interior of this ball for the patch. A path in $T$ starting in $H$
stays in $H$. Thus the stated local prohibition holds in both cases.
We can always restrict to smaller open patches.

If the three-clause conclusion holds densely in the patch, it holds
throughout it. The conclusion is closed, by compactness of all indices,
the simplex and the segment parameters. A single active branch
limiting to a tie is still an allowed segment endpoint. Every such
patch contains a nondegenerate compact connected subset by boundary
bumping. We prove the dense conclusion on two kinds of patches.

## The case with no graph arc

Suppose a relatively open patch contains no relatively open subarc
which is a Lipschitz graph over a linear coordinate in a chart.
At a dense set of points $p$ of the patch the limiting directions in
$F$ from the fixed base $p$ include every limiting short secant
direction of $F$ near $p$. This is the countable-cap argument in
[the secant lemma](LOCAL_GEOMETRY.md#a-lemma-on-accumulating-connected-sets).
In particular the directions are symmetric under negation. At the
same points require continuity, relative to $F$, of both sets of
outer extremizers in the Hausdorff topology. These compact-valued
maps have closed graphs. For a countable basis of closed balls in
the material space, exclude the relative boundaries of the closed
sets where the corresponding face meets that ball. This gives
lower semicontinuity on the remaining dense countable intersection
of open sets, and the closed graphs give upper semicontinuity.

Use angular coordinates at such a point and denote its compact
direction set by $\mathcal D$. Every linear functional vanishes
somewhere on $\mathcal D$. Otherwise the secant property gives a
uniform lower Lipschitz bound for that functional in a chart on
nearby pairs of $F$, using the chart differential to transfer the
functional. A small nondegenerate subcontinuum there projects
injectively to an interval. Above an interior subinterval its graph
is relatively open in $F$ by local injectivity, a contradiction.

Every single gradient annihilates $\mathcal D$. At every tie
$(g\cdot a)(h\cdot a)\le0$ for $a\in\mathcal D$, by differentiating
the tests at $a,-a$. In addition all outer extremizers in the same
row give the same derivatives along every $a\in\mathcal D$.
Indeed along a sequence in that direction each of the two chosen
extremizers at $p$ can be approximated by extremizers at the moving
base. Comparing a moving extremizer with the other fixed one in
that row gives one derivative inequality, and interchanging them
gives the reverse inequality.

If $\mathcal D$ spans a plane $P$, it contains the entire unit circle
of $P$ by the kernel property and symmetry. Every projected pair
therefore has zero on its segment, by strict separation in the plane.
The hypotheses on projected outer data in the lemma hold. Include
the closure of the single gradients. Its members are clause vectors
even at limiting ties. If there is no balance on two normal vectors,
the projected gradient lemma yields a common decreasing velocity,
possibly preserving one row as specified. With strict decrease, nearby
points in $T$ connect locally by the
[angular flow](../../../results/orourke-3d-sofa/upper/REMOTE_CONTACTS.md#local-paths-at-an-unbalanced-rotation).
For the preserved-row case the same conclusion holds. Here are details
that also justify using extremal witnesses. A failed test along a short
flow from a nearby feasible point would give, in the limit, an active
clause at $p$. Take extremizers at the failure and keep those material
indices for comparison at the start. A tight branch at most one at
the start either decreases strictly or is fixed exactly. This excludes
failure. At $p$ itself the flow gives strictly feasible points for
all sufficiently short positive times. If a gate remained tight along
times tending to zero with the fixed branch initially tight, its
companion would have to be strictly above one initially or at least
one at the later time. A limiting tight singleton in the fixed row
is impossible, since it is perpendicular to the axis and would have
to be strictly decreasing. At a limiting tie the companion derivative
is strictly negative, so its initial difference would have to exceed
one, again giving an active single branch in the fixed row at $p$
for those indices. If the outer witnesses of that initial test are
not extremal, replacing them by extremizers keeps the fixed branch
tight by feasibility and the companion strictly above one.
A tight slab in the fixed row is excluded in the same way. Hence the
flow from $p$ enters a strict open ball, and all sufficiently close
feasible starts can flow into that ball. This contradicts the local
prohibition.

If $\mathcal D$ spans three dimensions, any single gives a zero
gradient. In the remaining case all pairs have the same outer data
in (1), since now the row derivatives agree on a spanning set.
There is a raw balance, since otherwise strict descent is possible.
Indeed one uses the compact set of active gradients and both
extremizers at a failed test as above. In a raw balance replace each
$g(z)$ by the appropriate convex average of $g(z_{\min})$ and
$g(z_{\max})$ over the compact set of tie heights. Do the same
independently for each $h(z)$. This is exact by (1). Grouping terms
at each of the two heights gives a balance of at most two clause
vectors. A single tie height needs no averaging. This finishes the
case with no graph arc.

## A graph arc and the moving tests

On a relatively open graph arc use a linear chart coordinate $s$
as parameter. Work in a smaller open parameter interval with closure
inside the arc. For almost every $s$ we can make all the following
choices, writing $p$ for the rotation at $s$.

1. The graph has a nonzero angular derivative $v$ and both outer
   support functions are differentiable along it. These are Lipschitz
   functions. In either extremal row all witnesses at $p$ give the
   same derivative on $v$, by two-sided differentiation against the
   support function.
2. For **any** fixed active clause at $p$, any real $\tau$ and any
   $r_j\downarrow0$, there are bases on the arc at
   $s+\tau r_j+o(r_j)$ with active clauses of the same type whose
   indices converge to the chosen ones. To see this, take ties,
   slabs and single active gates with companion at least $1+1/m$
   separately, for positive integers $m$. Each graph of active
   tuples is compact on a closed parameter interval. Intersect the
   tuple factor with closed balls from a countable basis and project
   to the parameter interval. At almost every parameter, every
   resulting closed set containing the parameter has density one
   there. This implies the assertion. For a fixed ball containing
   the selected tuple, an interval of length comparable to $r_j$
   centered at $s+\tau r_j$ cannot be missing for large $j$.
   Shrink the relative interval length and the ball by a diagonal
   choice.
3. Along a subsequence there are $q_j\in F_j$ tending to $p$ with
   the **same** graph coordinate $s$. Use a closed cylinder inside
   the chart about a closed graph subarc, with end caps at the
   parameter endpoints, and with its lateral boundary disjoint
   from $F$. A thin closed tube about the graph with fibers in the
   coordinate planes suffices. By Hausdorff convergence the lateral
   boundary misses $F_j$ for large $j$, and $F_j$ meets the outside.
   Every component of the intersection with the tube meets an end
   cap by boundary bumping. Its coordinate image is an interval
   reaching at least one endpoint. Hence the projection of the
   intersection misses at most one interval, with length tending
   to zero by Hausdorff convergence on the open arc. Pass to a
   subsequence so these gaps accumulate at most at one parameter.
   At any other interior parameter the chosen points converge to
   the unique graph point in its fiber. Countably many tubes
   suffice to cover the arc.

Take angular coordinates by left exponentiation at $p$ and pass
to a subsequence. The coordinates of $q_j$ are $r_j d+o(r_j)$ for
$r_j\downarrow0$ and a unit vector $d$ independent of $v$. In fact
the differential of the graph coordinate is zero on $d$ and one
on $v$. Put $P=\operatorname{span}(v,d)$. At $p$, restrict the
outer witnesses at ties to those maximizing their contribution to
the derivative on $d$ among the corresponding outer extremizers.
Each such pair of witness sets is independent and nonempty. All
these choices have the same projected outer data on $P$, by part 1
and the definition. They include every limiting choice of outer
extremizers from rotations of coordinates $r_j d+o(r_j)$. Indeed
compare each moving maximum with each fixed outer maximizer at $p$
and divide by $r_j$, dropping the nonpositive initial deficit.
For the minimum row use its negative.

Let $G$ be the closure of the single gradients at $p$, including
all active slab gradients and the tight branch of each gate with
strictly violated companion. Use all outer extremizers in $G$.
Define the compact set $L$ in $v^\perp$ by
$$
 L=G\ \cup\!
 \bigcup_{\text{all ties at }p}\big([g,h]\cap v^\perp\big).
$$
Here and in $L$ use all outer extremizers. Two-sided differentiation
on the arc puts $G$ in that plane and guarantees that each displayed
intersection is nonempty.

For each single $g$ we have $g\cdot d\le0$. For a tie, including any
choice of its witnesses,
$$
  \min\big(g\cdot(d-\tau v),h\cdot(d-\tau v)\big)\le0
                 \quad\text{for every }\tau\in\mathbb R. \tag{3}
$$
Use the moving active clauses of part 2 at the shifted bases and
test their indices at $q_j$. The two differences at the shifted
base are exactly one. Subtract and divide by $r_j$. Feasibility
at $q_j$ holds with these indices even if its extremizers differ.

If the two derivatives along $v$ are not both zero, there is just
one $k\in[g,h]\cap v^\perp$ and $k\cdot d\le0$. When both derivatives
are nonzero they have opposite signs. Choose $\tau$ in (3) making
the two scalar products equal, to give the claim. When only one
derivative is nonzero make its scalar product arbitrarily large.
If both derivatives are zero, (3) only gives
$\min(g\cdot d,h\cdot d)\le0$.

## A strict first step away from a nearby component

Use just the following compact data for the projected gradient lemma.

* Take $g\in G$ with $g\cdot d=0$.
* Take the ties with the outer witnesses maximizing as above on $d$
  and $0\in[\pi g,\pi h]$.

The second test depends only on the height $z$ at a tie because
the projected outer data are fixed. Thus all combinations of the
selected witnesses are included. All the normal vectors of these
data belong to $L$ and annihilate $d$. If one vanishes or two point
in opposite directions, the claimed balance already follows.
In the other case take the velocity $Y$ from the lemma.

For some $\delta>0$ and all large $j$, the entire left rotation
from $q_j$ with velocity $Y$ up to time $\delta r_j$ stays in $T$.
Suppose otherwise. After extraction there are failures at positive
times $o(r_j)$. Take a violating slab pair or a violating gate with
both final outer extremizers, and pass to limiting indices. At
$q_j$ one of the same branches started at most one. Thus the limit
is active at $p$. If it is single, the tight gradient $g$ satisfies
$g\cdot d\ge0$ by comparing the failed test with the same indices
at $p$. This uses the strictly violated companion at $p$ for all
large $j$ in the gate case. Hence $g\cdot d=0$.

If the limit is a tie the extremizers maximize on $d$ as required.
Moreover
$$
  \max\big(g\cdot(d-\tau v),h\cdot(d-\tau v)\big)\ge0
                  \quad\text{for every }\tau\in\mathbb R. \tag{4}
$$
Indeed the violating indices of the sequence had at least one
feasible branch at the actual graph point at $s+\tau r_j$. Compare
with that point. This is a different comparison from (3). Equations
(3) and (4) imply $0\in[\pi g,\pi h]$. The two projected vectors
cannot be strictly positive together on any direction of $P$, by
(3) for positive $d$ coefficient, (4) for negative coefficient
and two-sided differentiation in the remaining direction.
Use strict separation of the projected segment from zero.

In either case the limit is among the data of the lemma. A branch
initially at most one at $q_j$ must decrease strictly throughout
these short flows, or be in the row fixed exactly by the flow. It
cannot end above one. This proves the assertion about the first step.

## Returning to the arc

Suppose $0\notin\operatorname{conv}L$. Take $W$ strictly negative
on $L$ by compact separation. Let $L_0$ be the closure of $G$ and
all the unique mixtures $k$ at ties where the two derivatives on
$v$ are not both zero. Every vector of $L_0$ is nonpositive on $d$.

We claim that for sufficiently small fixed $\delta>0$,
$$
               k\cdot(d+\delta Y)<0\qquad(k\in L_0). \tag{5}
$$
There is a minor issue with nonmaximizing outer witnesses. For a
tie with nonzero derivative in at least one row the mixing
proportions depend only on the two derivatives along $v$. Changing
the witnesses preserves them. In testing (5), maximize in each
outer row on $d+\delta Y$ among the original outer extremizers.
If (5) failed for arbitrarily small positive $\delta$, choose
singles or unique mixtures violating it, using these maximizing
choices for the ties. One may use actual generators in place of
their closure, with an error $o(\delta)$. A limit has zero product
with $d$ and nonnegative product with $Y$. In the tie case the
limiting witnesses maximize on $d$ and the limiting mixture has
zero projection on $P$. In the single case the vector belongs
to $G$ with zero product on $d$. Both contradict strict negativity
on every normal vector in the projected gradient lemma. This proves
(5). Decrease the first-step constant if necessary.

From the ends of the first steps flow with velocity $W$ up to
time $A r_j$, for any fixed positive $A$. These flows stay feasible
for all large $j$. In fact if a failure occurred, pass to a limit
of its indices and a limit $\alpha\in[0,A]$ of its time divided by
$r_j$. The failing angular coordinates are
$r_j(d+\delta Y+\alpha W)+o(r_j)$. For a single this contradicts
(5) and the sign on $W$, by comparison at $p$. For a tie with
a unique mixture use (4) with $d$ replaced by
$d+\delta Y+\alpha W$, comparing the failing indices with points
at $s+\tau r_j$. The maximum in (4) can be made equal to the
pairing with the unique mixture, or to the value of the branch
annihilating $v$ if just one does. Either choice contradicts
(5). At a tie with both derivatives zero on $v$, both gradients
belong to $L$ and strictly decrease on this second flow. Compare
with the feasible start of this flow using the failing indices.

Finally choose $A$ large enough that $d+\delta Y+AW$ is nonzero
and strictly negative on all of $L$, possible by compactness.
Join the resulting points radially back to $p$ in angular
coordinates. A failure at any positive fraction of a radius
would, after passing to a subsequence, give the same comparison
with scale equal to that fraction times $r_j$. The scaled direction
is now $d+\delta Y+AW$. At a double zero along $v$ both derivatives
in this direction are strictly negative, so (4) fails already at
$\tau=0$. All other limiting tests are excluded as on the second
flow. The origin of the chart is feasible. All the paths constructed
stay in a neighborhood shrinking to $p$. This contradicts the
prohibition on joining $F_j$ to $F$.

Thus $0\in\operatorname{conv}L$. Carathéodory in the plane $v^\perp$
gives at most three clause vectors. If two do not suffice, every
such balance must use a vector strictly positive on $d$. Otherwise
all its positive-weight terms would lie on $P^\perp$, where two
suffice. By (3) a positive term must come from a tie with both
derivatives along $v$ zero, one gradient strictly positive on $d$
and the other nonpositive there. This proves the finer statement.

### Why three clauses can be needed in the argument only on an axis

Suppose $v=(v_x,v_y,v_z)$ is not axial. The gradients for row $i$
annihilate $e_i$. Those also annihilating $v$ consequently lie on
the line $\ell_i=\mathbb R(v\times e_i)$. Suppose two clause
vectors in $L$ cannot balance. Then each of these lines carries
only one sign of nonzero individual gradients in $L$. By the preceding
argument there is a double zero at a height $z_0$ for some tie.
Both derivatives vanish there for every choice of its extremizers,
by equality of the outer derivatives along $v$. Fix representatives
$g_0,h_0$ there. Every single on the first or second row, and every
gradient at that double zero, is a positive multiple of $g_0$ or
$h_0$ in its respective row. All nonnegative combinations of the two,
other than the trivial one, are positive multiples of a clause vector
at that one tie. Denote this cone, including zero, by $D_0$.
It is pointed since the generators cannot be opposite.

At a different tie height $z$ the two derivatives are
$(z_0-z)v_y$ and $(z_0-z)v_x$. They cannot both vanish. If the
mixture $k$ uses proportions $\alpha,\beta$ with $\alpha+\beta=1$,
then $\alpha v_y+\beta v_x=0$. For the same outer witnesses as at $z$
we have
$$
 k=k_0+(z_0-z)(\beta,\alpha,0),\qquad
 k_0=\alpha g(z_0)+\beta h(z_0)\in D_0\setminus\{0\}.
$$
The added vector is on $\ell_z$. These statements include the case
of a zero mixing proportion. Any limiting single in $G$ that is a
tie endpoint belongs to the same description.

Now expand a finite balance in $L$ as a sum of terms in $D_0$
and terms on $\ell_z$. If its $D_0$ part is zero, pointedness leaves
only slabs and two suffice. Otherwise the net contribution on
$\ell_z$ is nonzero. If a slab in the balance points in that same
direction it cancels a positive multiple of the $D_0$ part, which is
already represented by one clause. If there is no such slab, some
weighted mixture $t k$ contributes a displacement on $\ell_z$ in
the direction of the net displacement. Write that net displacement
as $S u$ with $S>0$ and $|u|=1$, and the total cone part as $d_0$,
so $d_0+Su=0$. Among the mixtures with positive displacement in
direction $u$, choose the height giving the largest displacement
$s_*u$ **per unit weight**. Their mixing proportions are identical,
since $\alpha v_y+\beta v_x=0$ has at most one solution with
$\alpha+\beta=1$ here. At $z_0$ choose the smallest positive
multipliers of $g_0$ and $h_0$ independently, possible by compactness
and independence of witnesses. Use those two outer witnesses at the
chosen height. The resulting actual clause vector is
$k_*=k_{\min}+s_*u$, where all the mixtures contributing positive
displacement have cone parts in $k_{\min}+D_0$. Their combined weight
is at least $S/s_*$. Consequently
$$
          (S/s_*) k_*+\big(d_0-(S/s_*)k_{\min}\big)=0,
          \qquad d_0-(S/s_*)k_{\min}\in D_0 .
$$
Again at most two clauses suffice. All cases contradict the assumed
failure of a two-clause balance. This proves the axial restriction.

Every relatively open portion of the accumulation patch either
contains an open graph subarc or has none. In both cases the
three-clause property occurs in it. Closedness and boundary bumping
now prove the theorem.

## Scope for the volume problem

In the first alternative a continuum of general four-branch balances
can therefore be replaced by a continuum of three-clause balances
with the indicated restrictions. The alternatives involving an
infinite number of transfers are separate. A clause balance is a
necessary condition in this argument. It does not show that nearby
components exist, or that a passage of maximal volume is continuous.

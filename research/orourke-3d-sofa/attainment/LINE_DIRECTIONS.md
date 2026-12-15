# An inward direction for branches constant on a contact line

One may choose an inclusion-minimal material set in the relaxed
problem. For that choice the [opposite normals bound](TWO_CUBES.md)
has a consequence for **all** active normals perpendicular to a
contact line. No differentiability of the material or of a trace
is needed.

## Removing a terminal segment

Start with any relaxed maximizer and keep its marked connected
trace. Among its compact connected subsets of volume $V$ there
is one minimal under inclusion. Indeed, in any decreasing chain
the intersection is nonempty, compact and connected. If it were
separated into two disjoint nonempty compact sets, disjoint open
neighborhoods of them would cover some member of the chain, by
compactness. This contradicts connectedness of that member.
For each positive integer $j$ a member lies in the open
$1/j$-neighborhood of the intersection, again by compactness.
The closed neighborhoods therefore have volume at least $V$,
and continuity from above proves that the intersection has
volume $V$. The claim follows by the minimal element principle.
All old poses and labels work on the subset, so this choice
preserves relaxed maximality. One may recompute supports, add
labels and use any other feasible marked trace afterwards.

Write $B$ for such a choice. If $L$ is a line and $e$ is an
extreme point of $B\cap L$ along it, there is **no**
neighborhood of $e$ where $B$ is contained in $L$. Otherwise
take a small closed ball about $e$ there, of radius less than
the maximum distance from $e$ in $B$. The sphere meets $B$,
by connectedness. It meets it in only one point, since within
this ball $B$ lies on one half-line from $e$. Collapse the
part inside the ball to that point, fixing the part outside.
The maps agree on the sphere. Their continuous image is a
proper compact connected subset of the same volume.

## Active branches

Use [the normalized walls](TILTED_ROWS.md#statement-and-coordinates)
of a compact marked trace for $B$, including the endpoint tests.
Write each half-space as $f\ge0$ with $f$ affine of unit gradient
pointing inward. Some are required everywhere, including the
outer walls, and the other clauses are pairs $f\ge0$ or $g\ge0$.
Allow both kinds to be imposed at the same rotation, for example
the full walls and both redundant gates at a switch. Use compact
families of coefficients. At a point in $B$ an active branch
has value zero and, if paired, companion value at most zero.
This convention includes both branches at a tie.

Fix $k\in B$ on a line $L=k+\mathbb R D$ with $D\ne0$. Suppose
there is a point $e_0=k+t_0D\in B$ for some $t_0>0$. Suppose
also that for each paired branch $f$ active at $k$ with
$\nabla f\cdot D=0$ one of the following holds.

* The inequality $f\ge0$ is required on $B$ unconditionally.
* Its companion satisfies $\nabla g\cdot D<0$.

**Proposition.** There is a vector $w\perp D$ strictly improving
every active branch at $k$ perpendicular to $D$. The improvement
on this compact set of unit normals is uniform.

In fact, let $e=k+tD$ be the last material point on the line
in the positive direction. For each of the indicated normals
$n=\nabla f$, the inequality $n\cdot(z-e)\ge0$ is compulsory on
$B$ near $e$. In the second case this follows from
$g(e)=g(k)+t\nabla g\cdot D<0$. If there is no $w$, then zero
is in the convex hull of the indicated normals, by compactness
and strict separation in $D^\perp$. Take a finite convex
combination equal to zero, dropping zero weights. Every
inequality in this combination holds simultaneously on $B$
in some neighborhood of $e$. All must be equalities there.
The normals have rank at least two by [the pair exclusion](TWO_CUBES.md).
Since all are perpendicular to $D$, the common equalities
confine $B$ to $L$ near $e$. This contradicts the terminal
segment argument. The empty family causes no restriction.

## At an inner threshold

In one of the two [switch charts](GAP_AREA.md#hypotheses-and-statement)
let
$$
      k=(0,1,\alpha+\kappa),\qquad D=(0,1,\kappa).
$$
Assume $k\in B$ and that a high point $k+t_0D$ and a strictly
low point $k-t_1D$ belong to $B$, with $t_0,t_1>0$. Assume
the low point is free at the unmarked switch $p$ in the sense
of hypothesis 2 there. In particular each gate at every other
rotation has a strictly satisfied branch at this point.

The proposition applies. For any paired branch at another
rotation in the proposition, $f(k-t_1D)=0$, so
$g(k-t_1D)>0\ge g(k)$ by freeness. This gives the required
strict derivative. At $p$ the paired transverse branches
are imposed in full. In either chart a height branch has
nonzero derivative along $D$.

Here is a useful consequence if there is no strictly improving
direction for **all** active branches at the threshold.
There must be a branch $f$ at a different rotation with
$$
             \nabla f\cdot D>0,\qquad \nabla g\cdot D<0 .        \tag{1}
$$
Indeed if every derivative were nonpositive, $-D+\epsilon w$
would strictly improve all branches for sufficiently small
$\epsilon>0$, by compactness and the uniform strict improvement
at derivative zero. An unconditional active branch is
perpendicular to $D$ by the two material points. At $p$
the height branch in this chart points towards smaller $Y$,
and the other partial gate is redundant and strict unless
its own transverse inner equality holds. That transverse
equality is impossible at $k$, since $Z$ is strictly between
zero and one at the free low point and in $[0,1]$ at the high
point, and $k$ lies strictly between them. A branch with
positive derivative must therefore be paired at a different
rotation. Its low value is negative, so its companion is
strictly positive there and weakly failing at $k$. This proves
(1).

If points $b_j\in B$ approach $k$ with
$(b_j-k)/s_j\to-D$ for $s_j\downarrow0$, every branch in
(1) is tied at $k$. Indeed $f(b_j)<0$ eventually, forcing
$g(b_j)\ge0$. Thus in this case a failure of the direction
hypothesis requires a second inner corner at the same material
point, with the two derivatives of opposite strict signs.
This last test does not by itself eliminate such ties.

## Approaching from either end of the line

The same condition on a second corner works for a more local
test. Suppose $b_j\in B$, $s_j\downarrow0$ and
$$
            (b_j-k)/s_j\longrightarrow D\quad\text{or}\quad -D .
$$
Use a fixed compact family of normalized coefficients.
If there is **no** other gate tied at $k$ with opposite strict
signs of its two derivatives along $D$, then a single direction
strictly improves every active branch at $b_j$ for all large
$j$, with a uniform positive margin. The direction can be
used for all such sequences.

Indeed, any limit $f$ of active branches $f_j$ at $b_j$ is
active at $k$. If $\nabla f\cdot D>0$, it has a companion
$g$ with $\nabla g\cdot D<0$ as in (1), and $g(k)<0$ by
the no-tie assumption. In the case of approach along $-D$
the fixed $f$ gives $f(b_j)<0$ for large $j$, impossible
since $g(b_j)<0$. For approach along $D$, the varying
companions $g_j$ have $g_j(k)<0$, so $f_j(k)\ge0$.
Consequently $f_j(b_j)>0$, again impossible. All possible
limits thus belong to the compact set of active branches at
$k$ with nonpositive derivative. The direction
$-D+\epsilon w$ works on this compact set by the proposition,
and the uniform claim follows.

There is a refinement even when a second corner is present.
An obstructing limit with positive derivative requires the
tied gate to be approached by **other** gates. For approach
along $D$ the data satisfy $f_j(k)<0\le g_j(k)$ for large
$j$. For approach along $-D$ they satisfy
$g_j(k)<0<f_j(k)$ because $g_j(b_j)\le0$. The limiting
tied gate used repeatedly with fixed coefficients cannot
supply such a sequence.

## Locally required inequalities on an inner line

Choose inclusion-minimal material as above and assume hypotheses
1 and 2 of [the gap estimate](GAP_AREA.md). Use either chart.
Let $b\in B$ be **any** point with $X=0$. In particular it lies
on the line $L$ of direction $D=(0,1,\kappa)$ by hypothesis 1.
Call an active inequality $f\ge0$ locally required at $b$ if it
holds on $B$ in some open neighborhood of $b$. This concerns
the actual material, even if the test occurs in a disjunction.

**Lemma.** There is no positive linear dependence among the
normals of locally required active inequalities at $b$.

Indeed a finite positive dependence would force all its
inequalities to be equalities on $B$ near $b$. They have rank
at least two by [the opposite normals bound](TWO_CUBES.md).
Rank three isolates $b$, which is impossible by connectedness
and positive volume. In rank two the local material lies on
a line $L'$ through $b$. It must have points on both sides
arbitrarily close to $b$. Otherwise the same ball and collapse
argument as [above](#removing-a-terminal-segment) applies,
even if there are distant points of $B$ on the other side.
Since $X\ge0$ throughout $B$ and $X(b)=0$, this line lies
in $X=0$. The line equation for all contacts gives $L'=L$.

Choose a free strictly low contact $b_0$ on $L$ different from
$b$ and orient $D$ from $b_0$ toward $b$, reversing it if
necessary. Such a contact is available even if $b$ is the
initial free point, since that point has a
[free interval](SINGLE_OUTER.md) in the line.
All normals in the dependence are perpendicular to $D$.
For a paired inequality in the dependence at a rotation other
than the switch, $f(b_0)=0$ forces $g(b_0)>0$ by freeness,
whereas $g(b)\le0$. Thus $g$ decreases strictly along $D$.
At the switch a height alternative has nonzero derivative,
and transverse inequalities at the switch are imposed in full.
There is material strictly farther along the oriented line.
The [proposition](#active-branches) at $b$ now contradicts
the dependence.

Consequently, if there is no common strictly inward direction
at $b$, **each** positive dependence of active normals uses
an inequality $f$ in a tied gate for which
$$
   b_\ell\in B,\qquad b_\ell\longrightarrow b,\qquad
                    f(b_\ell)<0,\qquad g(b_\ell)\ge0.             \tag{2}
$$
A dependence exists by compactness and strict separation.
An unconditional inequality or one with $g(b)<0$ cannot
have (2). The existence of the sequence asserts more than
formal equality of the two branches.

At the switch the only possible such alternative at $b$ is
the height alternative in this row at $Y=1$. Indeed the other
row's threshold has its remaining transverse coordinate
strictly between zero and one, by interpolation from a free
low point and a high point in that other row. Thus for $Y\ne1$
the gate in (2) is at a different rotation. If $b$ lies
strictly between two material points of $L$, the derivatives
of the two tied branches along the line have product at most
zero. Otherwise both branches would fail at one of those
points. They cannot both vanish at a foreign tie by freeness
at $b_0$. This argument allows one zero derivative.
At $Y=1$ it still permits the redundant height alternative
in a dependence.

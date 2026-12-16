# From feasible rotations to full-size passages

Use the [closed corridor](../SOURCES.md#the-question-and-the-corridor)
at **any** clear length $M>0$. Let $B$ be nonempty and compact, and put
$$
 \Omega=\{R\in SO(3): RB+a\subset K_M\text{ for some }a\in\mathbb R^3\}.
$$
All interiors and boundaries of orientation sets in this note are
relative to $SO(3)$. The body need not be convex or semialgebraic.

**Interior criterion.** Suppose two legal poses have rotations in a
common connected subset of $\Omega^\circ$. There is a continuous legal
motion between those exact poses, at full size. In particular, if the
two poses are an entrance and an exit, the body passes.

The connected subset may fail to be path connected. Even when it is
an arc, we allow the motion to use nearby orientations off the arc.
It suffices that the rotations are interior. No positive translational
clearance or uniform slack in the pointwise disjunctions is assumed.
For instance, a closed ball of radius $1/2$ fits with every orientation
and has no entry clearance.

The [earlier interior contact analysis](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/extremal/BRIDGE.md#the-order-of-support-points-at-a-separating-rotation)
sought to recover the volume in a supremum by excluding certain
four-point limits. For an entire trace in the interior we can bypass
that test and move the given body itself. The
[alternating-width example](https://github.com/ViktorBystrov72/math/blob/759516e45b016fd66959613f8715383b70ba4c80/results/orourke-3d-sofa/extremal/POSE_LIFT.md)
shows why one cannot simply lift an arc in $\Omega$. Its critical
orientations reach the boundary.

## An interval and two kinds of arcs

At a fixed rotation write $x_p,y_p,z_p$ for $Rp$ and use subscripts
$+,-$ for extrema over $B$. Press against the walls $x=1$ and $z=0$
by setting the two translations to $1-x_+$ and $-z_-$. From any
legal placement, the straight slide to these values keeps $x$
nondecreasing and $z$ nonincreasing without crossing the outer walls.
This preserves both inner clauses. Put
$$
 A_R=\{p:x_+-x_p>1\},\qquad C_R=\{p:z_p-z_->1\},\qquad p\in B.
$$
The possible middle translations $t$ after pressing form exactly
the closed interval $I(R)=[L(R),U(R)]$, where
$$
 \begin{aligned}
 L(R)&=\sup\bigl(\{-y_-\}\cup\{M+1-y_p:p\in C_R\}\bigr),\\
 U(R)&=\inf\bigl(\{M+2-y_+\}\cup\{1-y_p:p\in A_R\}\bigr).
 \end{aligned}
$$
Here use the supremum on the first line and the infimum on the second,
including the outer height bounds even when a protrusion set is empty.
The interval is nonempty precisely on $\Omega$. The graph of these
intervals is compact by the closed corridor test, continuity of the
two pressing translations and boundedness of the middle translation.
In particular $\Omega$ is compact. Any two legal translations at
one rotation are joined by pressing, an interval slide and reversing
the other pressing slide.

Here is the useful asymmetry. On an arc with fixed first row of $R$,
the set $A_R$ stays fixed. Hence $U(R)$ is continuous along the arc.
Indeed the change in its infimum is bounded by $\sup_p|y'_p-y_p|$.
Choosing this upper endpoint lifts the whole arc. Likewise a fixed
third row keeps $C_R$ fixed and allows the continuous choice $L(R)$.
One may pause at the endpoints to join any specified legal translations.
Concatenating proves the same assertion for a **finite chain** of these
two kinds of arcs anywhere in $\Omega$, including its boundary.

## Four small rotations suffice

Write $X(s),Z(s)$ for left rotation about the world $x,z$ axes,
respectively, through $\arctan s$. Each preserves the corresponding
row. For any $A\in\Omega^\circ$ there is $\varepsilon>0$ such that
for $S\in SO(3)$ near $A$ all products
$$
 X(w)Z(v)X(u)Z(p)S,\qquad |w|,|v|,|u|,|p|<\varepsilon
$$
belong to $\Omega^\circ$. This follows from continuity at the four
zero parameters and $A$. The neighborhood can also be restricted to
any given open set about $A$.

Fix $0<\delta<\varepsilon$. Starting with $R=SA^T$ near the identity,
define, with indices $0,1,2$,
$$
 \begin{aligned}
 T&=Z(\delta)R,\\
 u&=-T_{20}/T_{10}, & D&=X(u)T,\\
 v&=-D_{10}/D_{00}, & E&=Z(v)D,\\
 w&=-E_{21}/E_{11}, & H&=X(w)E .
 \end{aligned}
$$
At $R=I$ the denominators are positive and $(u,v,w)=(0,-\delta,0)$.
They stay defined and the parameters stay within the required bounds
near $I$. The preliminary turn avoids a zero first pivot. The next
three turns eliminate the entries below the diagonal in order.
The upper triangular orthogonal matrix $H$ has positive diagonal by
continuity at $I$, so $H=I$. Thus the four turns take $S$ to $A$.
Vary one parameter at a time from zero to its indicated value, keeping
the earlier turns and setting all later parameters to zero. The entire
chain remains in the chosen open set.

On the feasible rotations, declare two rotations related when arbitrary
legal poses over them can be joined. The interval slides make this an
equivalence relation. The construction makes every class relatively
open on the given connected subset. Its complement is a union of the
other classes and is open there too. Hence there is just one class.
This proves the criterion.

## Allowing a turn from the boundary

A useful extension applies to a connected $F\subset\Omega$. At each
$A\in F\cap\partial\Omega$, suppose that one can assign to nearby
$S\in F$, including $A$, rotations $f(S)$ such that

* $f$ is continuous at $A$ relative to $F$, and $f(A)\in\Omega^\circ$,
* $S$ joins $f(S)$ in $\Omega$ by an arc with first or third row fixed.

For instance, one can check that the same small turn about $x$ is
feasible throughout for all these starts and finishes in the interior
at $A$. In the general condition the choice of row may vary with $S$.
The two fixed-row lifts and the four small rotations near $f(A)$ give
a path between arbitrary poses over $A$ and $S$. The same open-class
proof applies to all of $F$.

Thus if a relaxed body has no ordinary passage, **every** connected
rotation set in $\Omega$ joining its entrance and exit orientations
must contain a boundary point at which this extension fails. This
includes a maximizing relaxed body if $W(M)>V(M)$. It also applies to
a nonpassing body of volume $V(M)$ in case of equality of the two
suprema.

## A trace with infinitely many boundary encounters

Here is a separate sufficient condition. It can include switches that
admit no chosen turn into the interior. Suppose a compact connected
$F\subset\Omega$ joins the marked rotations and
$E=F\cap\partial\Omega$ is totally disconnected. Assume at each
$R\in E$ that

1. $I(R)$ is a singleton, **or**
2. there is a continuous choice $t(S)\in I(S)$ on a relative
   neighborhood of $R$ in $\Omega$.

Then the full-size passage exists. If the marks already have a
continuous orientation path in $F$, the total disconnectedness
assumption can be dropped. Neither assertion requires a finite number
of encounters. The proof uses two facts about compact metric spaces,
which we detail to make the role of the boundary explicit.

**Obtaining a path.** We may assume $E$ is nonempty. Use the rotation
angle metric on $SO(3)$. Enlarge $F$ inside $\Omega$ by adjoining small
closed balls centered on $F\setminus E$, with their interiors covering
that set. Choose them disjoint from $\partial\Omega$, of radius less
than one and less than half the distance of their center from $E$.
Take finitely many on each compact band
$2^{-j-1}\le\operatorname{dist}(R,E)\le2^{-j}$, with integer $j$.
These balls are locally connected by the usual rotation vector chart.
They are locally finite off $E$, and their only new accumulation points
from infinitely many bands lie in $E$.

The union $Y$ of the balls and $E$ is a compact connected subset of
$\Omega$, since it contains $F$ and every ball meets $F$. It is
locally connected off $E$. Indeed near any such point we have only
finitely many closed balls. Discard the ones missing the point by
shrinking the neighborhood and take the union of small connected
relative neighborhoods of the point in the others.

For clarity, any compact connected metric space locally connected
off a totally disconnected closed set $E$ is locally connected.
Otherwise some point $p$ has a proper closed relative ball $D$ of
radius $r>0$ in which the component of $p$ is not a neighborhood of
$p$. Here we use the equivalent criterion of arbitrarily small
connected neighborhoods at every point. Choose $p_n\to p$ in pairwise
distinct components of $D$ other than that of $p$. This is possible
because each finite union of such components is closed and misses $p$.
For large $n$ take the component containing $p_n$ in the closed ball
of radius $r/2$ about $p$. Each such component meets the sphere of
radius $r/2$ by boundary bumping. Indeed a component of a proper
closed set in a continuum missing the relative boundary would have
a clopen neighborhood in the closed set contained in its interior,
by equality of components and quasicomponents in compact spaces.
That neighborhood would also be clopen in the whole space.

Pass to a Hausdorff convergent subsequence of the smaller components.
Its limit is connected, contains $p$ and meets the smaller sphere.
Every point of this limit lies in $E$, since a connected neighborhood
inside $D$ at any point off $E$ would meet two different components of
$D$. This contradicts total disconnectedness. Apply this argument to
$Y$. By the Hahn–Mazurkiewicz theorem it contains a path $\gamma$
between the marks, and all its boundary encounters are in $E$.

**Lifting with controlled detours.** For a given orientation path we
start directly here. In the parameter interval let $J$ be the closed
set of times at which $\gamma$ lies on the boundary and has no local
continuous choice as in condition 2. It is closed because local
availability of a choice is open. At times in $J$ take the unique
normalized height from condition 1.

On the complement of $J$ there is an open cover by two types of
pieces. In a neighborhood with a continuous choice, follow $\gamma$
using that choice. At an interior orientation, work in an arbitrarily
small connected open rotation ball in $\Omega^\circ$. Between two
rotations of the ball use a finite chain of fixed-row turns inside
that ball, by the open-class argument above restricted to the ball.
In both cases arbitrary **normalized** heights at the ends can be
matched by pausing there and sliding vertically. All intermediate
poses can be kept normalized.

To spell out the subdivision, in each component of the complement
of $J$ use compact consecutive intervals with endpoints accumulating
only at its missing ends. Include a domain endpoint whenever it belongs
to the component. Subdivide each compact interval finitely by a
Lebesgue number for the indicated cover of its image. For interior
pieces require in addition that the ball diameter be less than the
distance of the compact parameter interval to $J$ when $J$ is nonempty.
At each subdivision point choose one normalized legal height shared by
the adjacent motions. Reparameterize each piece, including its pauses,
onto its allocated interval.

As time tends to a point in $J$, the rotation error relative to
$\gamma$ tends to zero. Indeed on a section with a continuous choice
the traversed orientations belong to the image of the subinterval,
whose diameter tends to zero by uniform continuity. On a detour the
ball diameter tends to zero by construction. Disjoint subdivision
intervals approaching $J$ have lengths tending to zero. The heights
must then converge to the unique allowed height there, by compactness
of the interval graph. This proves continuity also at $J$. Pressing
and reversing the endpoint slides complete the proof.

**Geometric examples of the hypotheses.** A strict opposite pair
$p\in A_R,q\in C_R$ with $y_q-y_p=M$ pins the normalized height to
$1-y_p=M+1-y_q$. A strict $z$ width below one gives the continuous
choice $-y_-$ nearby because there is no upper protrusion. Likewise a
strict $x$ width below one gives $M+2-y_+$. In particular if
$\operatorname{diam}B\le M$, at least one width is at most one:
two strict protrusions would have positive $x,z$ differences and
height gap at least $M$. In this case the only boundary rotations
requiring an additional check in the criterion are those where **both**
widths equal one. At such a double equality the interval can be wide,
and the alternating-width example warns against dropping the check.

## Verification

[RemotePoseLift.lean](RemotePoseLift.lean) checks pressing, the interval
formula and the two fixed-row lifts. [RemoteAxisTurns.lean](RemoteAxisTurns.lean)
checks the rotations, elimination and small parameters.
[RemoteInterior.lean](RemoteInterior.lean) checks the interior criterion,
the necessary boundary encounter and the extension using a turn from
the boundary. The compact-space argument in the last section is a
written proof. The [verification script](verify_exposure.py) audits
the Lean declarations. The general [attainment question](../../../research/orourke-3d-sofa/attainment/)
remains open.

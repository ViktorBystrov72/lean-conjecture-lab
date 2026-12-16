# Exact volumes with the same set of poses

For the [unit corridor](../SOURCES.md#the-question-and-the-corridor)
let $\mathcal V_M$ be the volumes of compact connected bodies that
pass by a continuous rigid motion. In $\mathcal W_M$ a compact
connected set of legal poses meeting both endpoint tests suffices.
Write $V(M)$ and $W(M)$ for the respective suprema.

**Volume intervals.** For every $M>0$,
$$
 \mathcal W_M=[0,W(M)],\qquad
 \mathcal V_M=[0,V(M))\quad\text{or}\quad[0,V(M)] .                \tag{1}
$$
This includes possible discontinuities of the normalized value.
Whether $V(M)$ itself occurs is the ordinary attainment question.
In particular at each $r>0$ the [critical length](REMOTE_FRONTIER.md)
satisfies
$$
 (M+1)^3r\in\mathcal W_M\iff M\le C(r).
$$
The [finite tests for ordinary passage](REMOTE_TIMED.md) can specify
an **exact** rational volume, including in the region between the two
one-sided limits.

Here is the stronger geometric assertion behind (1). Call two bodies
**equivalent** if the following data are identical at every $M>0$,
in the same material coordinates.

* The full set of poses placing the body inside the corridor.
* All rigid poses putting the body in the inlet and all those putting
  it in the outlet.

For **any** compact connected body $B$ and $0\le v\le |B|$, some compact
connected body $T$ of volume $v$ is equivalent to $B$. The body need
not have a passage. The same replacement works for every motion of
$B$ and conversely. With a null boundary one can take
$$
                  \partial B\subseteq T\subseteq B.              \tag{2}
$$
Every maximizing body, ordinary or relaxed, has a null boundary.
In particular (2) is available even at $v=0$ for such bodies.
For a saturated body the [boundary itself](REMOTE_SHELL.md) is connected,
works at volume zero and determines the whole body. No semialgebraicity
or path connectedness of the material is asserted.

With a positive allowance, [finite unions of cubes](REMOTE_SOLID.md)
with connected dense interior realize precisely $(0,O(M))$. They
can keep prescribed marks in their interior, at the cost of an
arbitrarily small reduction in the allowance.

## An open set of safe material points

Order world points by
$$
 a\prec b\iff a_x<b_x,\quad a_y>b_y,\quad a_z<b_z.
$$
If $a\prec p\prec b$ and both ends lie in $K_M$, then $p$ also
lies there. The outer wall bounds pass between the endpoints.
For $x\ge0$ or $y\le1$ use the lower point $a$ in this order.
For $y\ge M+1$ or $z\le1$ use $b$. The inlet and outlet conditions
are each preserved too. The order is invariant under translation.

Let $U(B)$ be the set of points $p$ such that for every $R\in SO(3)$
there exist $a,b\in B$ with $Ra\prec Rp\prec Rb$. The two points
may depend on the rotation. Consequently every pose valid on $B$
is valid on $B\cup U(B)$. Strict inequalities give an open condition
on $(p,R)$. Compactness of $SO(3)$ shows that $U(B)$ is open.

**Almost every point of $B$ belongs to $U(B)$.** Fix a direction $d$.
Let $E$ consist of the points $p\in B$ at which $p+d/(n+1)\notin B$
for every integer $n\ge0$. It is measurable. If it had positive
measure, Steinhaus's theorem would put a neighborhood of zero inside
$E-E$, contradicting the definition at a sufficiently large $n$.
Take a countable dense set of directions and their negatives.
Outside a single null set in $B$, each of those directions works.
For any $R$ choose such a $d$ with $0\prec Rd$, using the open
octant containing $R^t(1,-1,1)$. The two steps in the chosen opposite
directions need not have the same length.

Say that $B$ is saturated here if adjoining material in $U(B)$,
while keeping a compact connected superset, cannot increase volume.
An ordinary or relaxed maximizer has this property since every
witness survives. At a point in $B\cap U(B)$ attach a sufficiently
small closed ball in $U(B)$. Any part of its interior missing from
$B$ would give an open set of positive additional volume. Thus
$B\cap U(B)\subseteq\operatorname{int}B$, proving
$|\partial B|=0$. Each boundary point of a saturated body has a
rotated open octant with vertex there disjoint from the body.

The [26 height functions](REMOTE_HEIGHTS.md) give a separate
construction using the individual wall clauses. The present proof
of the null set argument uses only the two opposite octants.

## Keeping a closed set while removing material

We use sup-norm balls, so a sphere is the connected surface of a
cube. Let $B$ be compact connected with $|\partial B|=0$, and let
$Z\subseteq B$ be closed. For every $|Z|\le v\le|B|$ there is a
compact connected $T$ with $Z\subseteq T\subseteq B$ and $|T|=v$.
No connectedness of $Z$ is required.

First suppose $|Z|<v$. Work with closed balls contained in
$V=\operatorname{int}B\setminus Z$. Beginning with $K=B$ and
skipping any open ball disjoint from the current $K$, replace $K$ by
$$
 K_{x,t}=(K\cup\overline B(x,t))\setminus B(x,t)
        =(K\setminus B(x,t))\cup\partial B(x,t),\qquad t>0.
$$
A replacement preserves compactness, $Z$ and the null boundary
condition. The new boundary is contained in the union of the old
boundary and the sphere. The added surface can restore points
removed on a previous step. Its volume is zero.

**Connectedness.** The union with the closed ball is connected since
the ball meets $K$. If the replacement had a separation, the whole
sphere would be on one side. Add the open ball to that side and
restrict the other side to the exterior of the closed ball. This
separates the connected union, a contradiction. The argument works
even when $K$ contains no paths connecting the points in question.

**Hitting the target.** At radius zero the volume equals $|K|$.
The volume at radius $t\ge0$ is
$$
               |K\cup\overline B(x,t)|-(2t)^3 .
$$
It varies continuously since the variation of the first term between
two radii is bounded by the volume of the intervening shell.
A strict decrease implies that the open ball meets $K$ at the
chosen radius, so the connectedness check applies there.

Cover $B\setminus V$ by an open set of volume strictly below $v$.
The compact remainder is covered by finitely many open balls with
closures in $V$. If the target were skipped, perform all those
removals at full radius whenever the ball meets the current body.
The final volume would still exceed $v$. Yet outside the small open
set, only points on the finitely many added spheres could remain.
This proves the assertion for $|Z|<v$.

At the endpoint use nested compact connected bodies containing $Z$,
each time halving the excess above $|Z|$ while keeping null boundary.
If the excess vanishes, simply repeat that body. The intersection
is compact and connected, and has volume $|Z|$ by continuity of
measure from above. This step permits $Z$ to have zero measure.

## The boundary determines every pose

For an interior point $p$ of a compact body, and any $R\in SO(3)$,
the two rays through $p$ with directions $\pm R^t(1,-1,1)$ meet
$\partial B$ at positive distances. Hence
$$
                   B\subseteq\partial B\cup U(\partial B).
$$
Every set between $\partial B$ and $B$ has precisely the same pose
tests. Taking $Z=\partial B$ proves (2). The argument also preserves
the extra axial inequality for the strong exit.

For a body with arbitrary boundary form
$H=\overline{B\cup U(B)}$. It is compact, since the identity frame
bounds $U(B)$ by the coordinate box of $B$. All wall predicates are
closed, so all poses of $B$ still work on $H$. Let $C$ be the
connected component of $H$ containing $B$.

One has $U(C)\subseteq U(B)$. Indeed strict comparisons witnessed by
points of $C$ still hold after approximating them by points in
$B\cup U(B)$. Replace any lower witness in $U(B)$ by a still lower
one in $B$ for this frame, and similarly for upper witnesses.
Consequently any connected enlargement of $C$ inside $C\cup U(C)$
lies in the same component of $H$. This proves saturation of $C$.
Now $C$ has null boundary, $|B|\le|C|$, and $B,C$ are equivalent.
Apply (2) to $C$ to finish the general case.

One can also retain a specified closed set $Z\subset B$ at every
volume between $|Z|$ and $|B|$. Protect $\partial C\cup Z$ in the
same argument. Its volume is $|Z|$. This simultaneous prescription
of material and poses preserves both tips of the
[sharp diameter example](REMOTE_DIAMETER.md#diameter-clearance-and-prescribed-volume),
even at volume zero.

Finally, (1) follows from existence of a [relaxed maximizer](REMOTE_LIMITS.md)
and approximation to the ordinary supremum by passing bodies.
One can also require the same motion in the normalized box with a
fixed translation bound and fixed bounds on oscillation. For this
version apply the ball cuts to half-size material inside $B\cup U(B)$.
This set stays in the box, and its doubled copy inherits all the
posed wall tests.

## Fixed traces and exact pose classes

Fix a compact connected set $K$ of rigid poses, with marked inlet
and outlet poses $g,t\in K$. Form the material set
$$
 A=g^{-1}(\mathrm{inlet})\cap t^{-1}(\mathrm{outlet})\cap
      \bigcap_{u\in K} u^{-1}(K_M).
$$
It is closed. For each $p\in A$, connectedness of $K$ gives a pose
$u\in K$ with $(up)_y=1+M/2$. There $x,z$ must both lie in $[0,1]$.
Taking inverse images of this one compact square by the compact
family of poses bounds $A$. Thus $A$ is compact, despite the two
unbounded arms. The pose $u$ can depend on $p$.

If $A$ is nonempty, the volumes of compact connected bodies using
these poses and marks are **exactly**
$$
           [0,\max\{|C|: C\text{ a connected component of }A\}].
$$
Indeed each component is compact. For each $d>0$ there are only
finitely many of volume at least $d$, by disjointness and finite
total volume. Even in a nonempty subfamily of components a maximum
exists. Take any positive volume in the subfamily and compare the
finitely many at least that large, or take any member when all have
volume zero. Every connected body lies in one component, and every
smaller volume occurs by the equivalence theorem applied to a
largest component. This covers the trace of a prescribed continuous
motion, with the same parametrization.

There is a second, more restrictive interval. Given a compact
connected body $B$, let $E(B)$ comprise the material points passing
**every** pose test that $B$ passes, over all positive gaps. Impose
each test separately, including inlet and outlet. Then $E(B)$ is
closed and contains $B$. If $B$ admits a relaxed passage at even
one positive gap, $E(B)$ is contained in the corresponding $A$, so
it too is compact. For each component $C$ of $E(B)$ test whether
every pose test passed by $C$ also holds on $B$. At least the
component containing $B$ qualifies. A body equivalent to $B$ lies
in a qualifying component, since the extra test is inherited in
passing to a superset. Hence
$$
 \{|T|:T\text{ compact connected and equivalent to }B\}
   =[0,\max\{|C|:C\text{ a qualifying component of }E(B)\}].
$$
This reasoning needs no closedness assumption on the subfamily.

In particular $v\in\mathcal V_M$ precisely when some **zero-volume**
compact connected body admits an ordinary passage and its equivalence
class contains volume $v$. For $v=V(M)$ this asks for a passing class
whose maximum is $V(M)$. Asking only for a zero-volume passage drops
the essential condition. Also, if a particular relaxed body has no
ordinary passage, the very same obstruction occurs at every smaller
volume down to zero, for equivalent bodies. A failure for one body
does not by itself separate the two optimal volumes.

## Verification

All files in this table are part of the [combined Lean check](verify_exposure.py).

| Claim | Lean source |
| --- | --- |
| Open set, almost-everywhere inclusion and simultaneous pose inheritance | [RemoteSafeCore](RemoteSafeCore.lean) |
| Connected cuts, continuity, finite cover and arbitrary preserved properties | [RemoteShave](RemoteShave.lean) |
| Exact ordinary and relaxed intervals, prescribed volume and timed tests | [RemoteVolumeSets](RemoteVolumeSets.lean) |
| Null boundary for every maximizer and missing octant | [RemoteSaturation](RemoteSaturation.lean) |
| Keeping an arbitrary closed set, including the lower endpoint | [RemoteProtectedSubset](RemoteProtectedSubset.lean) |
| Boundary controls all poses, completion and equivalence down to zero | [RemotePoseClass](RemotePoseClass.lean) |
| Compact material sets for a trace and for all pose tests, maximal components | [RemoteContainers](RemoteContainers.lean) |
| Prescribed marks and all legal poses together | [RemoteMarkVolume](RemoteMarkVolume.lean) |
| Intervals for a fixed trace and an exact pose class, reduction to volume zero | [RemoteClassMax](RemoteClassMax.lean) |

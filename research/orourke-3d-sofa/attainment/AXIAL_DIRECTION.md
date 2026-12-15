# An axial switch needs more than the low part of the partial face

Use the hypotheses and notation of the
[weak overlap theorem](WEAK_HEIGHTS.md), including selection on
the whole marked component, a free low point in row $i$ and
$u=\sigma s_i\ge0$ locally on $F$. Assume that every sufficiently
near switch in this component satisfies
$$
                         u=x=0 .                                 \tag{1}
$$
Here $x=k_j$, $v=-k_i$, $\rho=-\sigma\nu_j$ and $U$ is the signed
transverse coordinate of row $j$. No bound on $x/u$ is assumed
on the rest of $F$.

**Theorem.** There is no finite $d$ such that
$$
 U(o)-U(b)+d(Y(o)-Y(b))\le0
       \qquad(o\in O_j,\ b\in I_j,\ Y(b)\ge1).                  \tag{2}
$$
In particular even if the full direction in row $j$ is unavailable
solely because of its low contacts, (1) is impossible.

## The vertical direction

There are distinct switches tending to $p$. There $v>0$ by the
fixed outer and free low test of row $i$, since $u=0$.
Consequently every outer height in row $i$ is at least every
inner height. In particular $I=[c,\infty)$ in the notation of
the weak overlap proof. A positive vertical increment in $v$ is
feasible to first order in this full row. In row $j$ the transverse
form on the axis is unchanged **exactly**, at every $v$.

For clarity, consider the common node of that proof, in the order
$(u,v,x)$,
$$
                    z=(r,cr,dr).
$$
Join it first in $F$ to $a=(0,r,0)$ by
$$
       (t,ct+r-t,dt),\quad 0\le t\le r,                         \tag{3}
$$
and join $a$ to $p$ on the axis in $P$. Along (3) the full
direction is in the cone $v\ge cu$. Moreover $u+|v|$ is bounded
below by a positive multiple of $r$, by compactness after division
by $r$. This gives the full disk margin. The partial test holds
to $o(r)$ since at every limiting transverse pair with inner
height at least one its derivative is nonpositive by (2), and
strictly lower inner points have height slack. On the axis both
widths hold to $o(r)$ on the old body, and the disk uses the low
alternative in $P$. The same argument works with the displaced
material of the last comparison, adding its prescribed tolerance.
Here one uses the unconditional outer tests at $p$ and the
improvement of the two zero order inner tests. The threshold
displacement is away from the actual end.

## Changes to the two cuts

Suppose (2) holds. Run the proof of the weak overlap theorem
under this assumption in place of the all-pair direction. We
detail the uses of that direction.

* On the central part the old switches are axial. Join them
  radially to $p$ in $P$. Use (3) for each required join to the
  common node. The ratio comparisons with a switch use
  $u=x=0$ and the original full width there. In particular
  $q_H=0$ on every such switch.
* On the exterior, a changed switch can only be on the large
  $v$ part, since $x-du=0$ and $p_1=0$ on the axis. Join it to
  its image by the interpolation in **$F$**. The original axial
  point is retained in $P$ as well. The $v$ coordinate on the
  interpolation is at least $B_0r-O(r)$, giving the disk margin.
  The full row increments are in its cone. For the partial gate,
  a failure in both alternatives by order $r$ must have a limiting
  inner height at least one. At such a pair (2) suffices for
  transverse preservation. The old width at the switch was full,
  so this alone proves the gate comparison. At a switch on a
  common edge include both prescriptions, with their common
  original switch. At the top of the taper the interpolation is
  constant.
* At all other exterior changes using $d$, the only implication
  needed for the partial test is that a new transverse failure
  by order $r$ with possible height failure already had transverse
  failure at its source. The same limiting-pair argument gives
  this implication. It includes the auxiliary segments used
  for comparison in the central component. In the small-depth
  comparison on the sloping edge the pair is at $L$, so (2)
  also gives the required sign for the increment at that scale.
* In the interval test the exclusion above $d$ and the transfer
  of transverse failures to the left endpoint use (2) only
  for limits with $Y(b)\ge1$. Indeed any selected inner point
  fails in height at some trial tilt along the sequence.
  The common node has the required transverse test for all
  these limits. All $A_l\le d$ come from threshold pairs.
  A fixed separation with nonzero tilt uses a positive height
  response to prevent escape through the axis, exactly as in
  [the crossing argument](WEAK_HEIGHTS.md#the-two-separations-with-a-vertical-ray).
* The mixed pair implies $d>0$ using its lower threshold.
  The inequalities for $U_O$, the profile bounds and the ordered
  depths on the curved boundary use the direction only against
  thresholds and strictly high inner points. In the finite
  gate tests the required inequality on the outer face is
  $U(o)+d(Y(o)-1)\le w$ for a threshold coordinate $w$.
  This is part of (2).

All additions at a switch have connected fibers over it and
the incidences are closed. Take the smaller of the positive
disk constants from (3) and the earlier proof when choosing
the prices of the cuts. The same contradiction now proves the
theorem.

## Directions at the boundary of the axis

Write $T=\{U(b):X(b)=0,\ Y(b)=1,\ b\in B\}$,
$E=B\cap\{Y=0\}$ in row $j$. Then $E$ has positive area, and
some $b\in T$ has
$$
                  \rho b>z_0=\min_{m\in E}\rho U(m).             \tag{4}
$$
Indeed apply the [one-label variation](END_VARIATION.md)
with zero roll, $d_i=-1$ and $d_j=0$. Both full derivative
conditions hold. The free disk given by the weak overlap proof
has positive area and $-Y_i-h_i>0$ on it, since $h_i\le-1$.
Thus the cost on the other end is strictly positive, proving
(4) even using the original end in place of the minimal one.

Suppose in addition
$$
                    |x|\le C u\quad\text{locally on } F.        \tag{5}
$$
This follows, for example, from both strict height signs using
the strictly high inner contacts in row $j$. The proof uses
the fixed pairs and $s_j=\sigma u\pm vx$ as in the weak overlap
theorem.

There is a finite $d$ satisfying the inequality of (2) for every
strictly high inner point and for every threshold point
satisfying (4), simultaneously. To see this, take opposite-color
switches tending to $p$. Their components in $P$ shrink to $p$
by finiteness of the large components. Each meets the closure of
$S_0\setminus P$. Otherwise a clopen neighborhood of the component
in $P$ disjoint from that closure would separate $S_0$. Thus we
obtain switches $q_n\ne p$ tending to $p$ on this boundary. At
each, $v_n>0$ and $u=x=0$. Choose points of $S_0\setminus P$
within chart distance $v_n/n$ of $q_n$. They have $u>0$ by
(5), since a point of $F$ on the axis is a switch. Take a limit
$d$ of $x/u$ there. The height test fails eventually on each
fixed strictly high point. At each fixed threshold satisfying
(4) its excess against a minimizing $m$ is
$v_n(\rho b-z_0)+o(v_n)>0$. The transverse test is compulsory.
Its remainder on a fixed pair after the linear terms is
$o(u)$, since $x=O(u)$ and $s_j=\sigma u\pm vx$, even if
$v/u$ diverges. This proves the claim.

For $\rho=-1$ the least coordinate $L=\min T$ then satisfies
(4). The inequality at $L$ gives it at every threshold, in
contradiction with the theorem. Thus under (1) and (5) only
$\rho=1$ and $L\le\min_E U$ can remain. In particular the
direction at the boundary is already enough to settle one
of the two signs without a geometric assumption on any other
face.

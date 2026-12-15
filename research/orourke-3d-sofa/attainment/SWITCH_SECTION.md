# Removing just one label at a switch

Consider a relaxed maximizer $B$ with a compact connected marked
rotation trace $S$. Use [the two charts](TILTED_ROWS.md#statement-and-coordinates)
at an unmarked switch $p$ of unit transverse widths. Use all available
labels on $S$. Suppose distinct switches of $S$ approach $p$ and,
**in each row**, there are both strict signs among the differences
$Y(o)-Y(b)$ for $o$ on the outer face $O=\{X=1\}\cap B$ and $b$ on
the strictly high inner face $I_h=\{X=0,Y>1\}\cap B$. Write $I$ for
the whole inner face.

Fix a row $i$ having a [free low point](FREE_SECTOR.md) and let $j$
be the other row. A full pose of row $i$ means one bearing its full
label, including a switch. Call that label $F$ and the other $P$.
In $F$ row $j$ has a partial gate. For $i=1$ these labels are $D,A$
respectively. The analogous choice for $i=2$ exchanges the labels.

**Theorem.** If full poses of row $i$ approach $p$ from just one
slope sign $\sigma$, all the following hold.

1. The **entire** trace is locally on this side of $p$.
2. The end $E=\{Y_j=0\}\cap B$ has positive planar area, even on
   every inclusion-minimal connected compact subset of volume $V$.
3. In row $j$ some outer point is strictly below one. There is a
   point $b$ of that row with $X=0,Y=1$ and a real $k$ such that
   for $L_d(z)=dY(z)+\sigma Z(z)$ and $h(d)=\max_O L_d$,
   $$
                 L_k(b)<h(k)\le\inf_{I_h} L_k .                 \tag{1}
   $$
   In fact for **every** $d$ satisfying $h(d)\le\min_I L_d$,
   $$
           k<d,\qquad \inf_{I_h} L_d-L_d(b)\ge h(k)-L_k(b)>0.  \tag{2}
   $$
   There is at least one such $d$. At every small positive
   scale there must be a rotation on $F$ obstructing the change
   described below.

Consequently, if both signs occur on $S$ and each row has a
free low point, then **both signs occur in each full label** and
all projected contacts in each row lie on a line $Z=\alpha+\kappa Y$.
The same conclusion holds if just one end has area zero, or if just
one row has no outer point below one, provided each row has a free
low point. Indeed failure in one row would imply a one-sided trace
and hence failure also in the other. These conclusions need no common
inward direction at either threshold or on the side faces. They
allow more than one outer contact.

## First-order data

Use the exact parameters $s_1=t,k_1=c,s_2=v,k_2=a$, where $v=t+ac$.
The transverse form in row $l$, up to an additive constant, is
$(X+k_lY+s_l Z)/\sqrt{1+k_l^2+s_l^2}$. The two strictly high pairs
of opposite height signs in each row continue to need the transverse
inequality at all nearby poses. On these pairs,
$$
 k_l\Delta Y+s_l\Delta Z\le(k_l^2+s_l^2)/2 .
$$
Absorbing the quadratic term gives $|k_l|\le C|s_l|$. Thus each
slope vanishes locally on $S$ only at $p$, and $s_j=s_i+O(s_i^2)$.
Choose a small closed chart ball about $p$ missing the marks, on
whose boundary in $S$ both absolute slopes are bounded below.
All changes will be made inside this ball.

Set $s_i=\sigma r$ with $r>0$. Every limit $d$ of $k_j/r$ at
switches on this side satisfies $h(d)\le\min_I L_d$ in row $j$,
by taking a derivative of each fixed full pair inequality. Fix
any such feasible coefficient $d_*$, and in row $i$ fix any feasible
coefficient $K_*$ defined likewise. Also, any subsequential limit
$K$ of $k_i/r$ at poses of $F$ satisfies the full inequalities of
row $i$. For row $j$ the analogous limit $k$ need only satisfy
$h(k)\le\inf_{I_h}L_k$.

We use the following elementary convention for approximate tests.
On a compact family of material pairs, if the original difference
at $p$ is at most one and every limiting derivative on pairs tight
at $p$ is nonpositive, then the excess over one is uniformly $o(r)$.
Otherwise take a subsequence giving excess at least $\epsilon r$,
and pass to the limiting pair. All the row expansions are uniform
on bounded material sets. We also use this argument for varying
families by testing all possible limits of the selected pairs.

## The material to be gained

Let $b_0$ be the free low point in row $i$. In $X_i=0$ take a small
sector from $b_0$ with $\sigma\Delta Z>0$ and
$|\Delta Y|<\sigma\Delta Z/(2C+2)$, enlarging $C$ first to bound
the chosen feasible coefficients too. The
[sector argument](FREE_SECTOR.md#a-one-sided-approach-would-give-a-disk-on-the-low-face)
places the sector and a small inward thickening in $B$.
For each sufficiently close distinct pose of $F$ the inner
transverse inequality improves on a closed disk $D_0$ strictly
inside this sector by at least $\gamma |s_i|$ relative to $b_0$,
with $\gamma>0$. The same linear estimate holds in each of the
limiting full directions just considered and their convex hull.
The disk is a positive distance from both ends, from the threshold
of its row and from the opposite transverse faces. At poses of
$P$ near $p$, the height branch is uniformly strict there.
The other rotations away from $p$ have uniform strictness on the
disk for each fixed compact set excluding $p$.

Our addition is the slab $D_0$ swept outwards a distance $\gamma' r$
in the negative $X_i$ direction, with a sufficiently small constant
$\gamma'>0$. Denote its union with $B$ by $B_r$. The volume gain
is $\gamma' |D_0|r$. At unchanged rotations of $F$ outside
$|s_i|<r$ locally, all full tests on $B_r$ hold by the disk margins
and compactness. The added points are strict on the outer side of
row $i$, on the other transverse pair, and at the height extremes
at nearby poses. Thus they do not change the relevant outer supports
or height extrema. On $P$ the local partial clause for row $i$ uses
the strict low alternative. Away from $p$, strictness of the disk
applies to the normalized material clauses including the outer walls
and the marks. This verifies the retained requirements. We will
discard the **full** test for row $i$ at $p$.

## A connected replacement

Take all of the old $P$ copy. From the $F$ copy remove the relatively
open local part $|s_i|<r$, including its occurrence of $p$.
Keep the boundary $s_i=\sigma r$ in $F$. Make the following joins.

* Join every old switch of the local closed band $|s_i|\le r$ to
  $p$ by the radial segment in coordinates $(s_i,k_i,k_j)$, using
  **only** $P$. Also join $p$ in $P$ to the rotation with coordinates
  $(\sigma r,rK_*,r d_*)$ along its radial segment. Both transverse
  widths on $B$ are at most $1+o(r)$ on these segments. For the
  old switches one can also interpolate each pair to obtain
  $1+O(r^2)$ by the bounded second derivatives. The extra material
  uses the strict height alternative of $P$.
* For every boundary pose of $F$ interpolate $k_j$ to $r d_*$
  keeping $s_i,k_i$ fixed. Use $F$ on this join. The row $i$
  full test is unchanged. In row $j$, each transverse difference
  initially at most one remains at most $1+o(r)$, by interpolation
  between its initial value and a first-order full direction,
  with $O(r^2)$ interpolation error. The initially failing
  transverse differences need a separate gate check below.
* At $k_j=r d_*$ interpolate $k_i$ to $rK_*$ on $F$. Both rows
  are full to $o(r)$ on $B$ by convexity of the linearized
  inequalities. The disk improvement in row $i$ is uniform for
  the interpolated coefficients, so both full tests hold to $o(r)$
  also on $B_r$. At the common endpoint use both labels.

When setting $s_i,k_i,k_j$ the remaining slope is fixed by $v=t+ac$.
These are genuine rotations. The inserted network is compact and
connected as a union of compact families of segments meeting the
displayed common joins. The resulting union of rotations is connected.
Indeed, in a separation, the part missing the network comes entirely
from retained rotations. All intersections of the removed closed
$F$ band with the retained copies are on the network, by the
boundary joins and the joins at old switches. Thus this part and the
rest of the original trace with the closed band restored would
separate $S$. This argument also works with an empty level of $F$.
The labels give a closed cover, with both tests at intersections,
including accidental intersections. Only the assigned labels are
required. All marks are preserved.

## The excess that must occur

On the second join, let $J$ denote the unit height coordinate of row
$j$ measured from its low end, ignoring translations. Use a difference
$J(b')-J(m)$ for $b',m\in B$. The partial test at $b'$ requires
the transverse difference against any outer witness $o'$ to be at
most one, or this height difference to be at most one.

There exists $\epsilon>0$ such that **for every sufficiently small
$r$** on some second join both differences exceed $1+\epsilon r$
for a triple $o',b',m$ of old points. Otherwise along a sequence
of radii all tests on $B_r$ are satisfied up to $o(r)$. In this
assertion the added disk slab never supplies a new failure, by the
strict margins at the other row and ends. Scaling the connected
$B_r$ by $1/(1+o(r))$, using a nonnegative error, gives a body of
volume greater than $V$ on a connected marked trace by
[normalization](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md).
There is a strict diameter margin. This contradicts maximality.
Scaling is only a way to compare volumes of competitors.

There is a separate proof that $E$ must have positive area.
Take any minimal compact connected $B'\subset B$ of volume $V$.
Such a set contains the disk by the inward thickening and closedness.
Suppose $|B'\cap E|_2=0$. Trim $B'$ at $Y_j\ge C_0 r$ for a
sufficiently large constant $C_0$. This loses $o(r)$ in volume by
compactness and integration along the axis, since the transverse
projections of the discarded points approach the area-null end.
The cut makes every old height alternative needed on the second
join valid. In fact the form $J$ on any of these joins differs from
$Y_j$ by at most $C_1r$ up to an additive constant. If the initial
transverse test failed, the old height alternative gives
$Y_j(b')\le1+2C_1r$. Taking $C_0>4C_1$ suffices.

For connectedness use the [end directions](END_PRESSURE.md#directions-on-the-end-plane)
on $B'\cap E$, including the inward direction of the unconditional
end test $Y_j\ge0$. As in the
[inward displacement argument](MOVING_SLABS.md#local-changes-preserve-the-material-component),
a fixed small displacement into the old tests near that end takes
$B'$ above the cut. More explicitly, use a partition of unity on
small neighborhoods of the end contacts for a field improving all
locally relevant old branches and $Y_j$, tapered to zero away from
the end and supported away from the disk. An old point and its
image are joined by a segment satisfying the old tests and with
nondecreasing $Y_j$. The image and these segments lie in $B'$:
the old local feasible intersection is an epigraph with a strict
open side, so its small attached pieces lie in $B$ by maximality
and then in $B'$ by closedness and equality of volumes. Thus
the retained set is connected for small cuts. The empty end needs
no displacement. Attach the disk slab to the retained set.
Scaling away the remaining $o(r)$ error again contradicts maximality.

## A separated point at the threshold

Choose obstructing triples as above and pass to limits as $r\to0$.
Use $X,Y,Z$ of row $j$ from now on. Write $K,k$ for the limits of
$k_i/r,k_j/r$ at the initial boundary poses, $\theta$ for the
limiting interpolation weight and $d=(1-\theta)k+\theta d_*$.
The limiting outer and inner points $o,b$ satisfy $X(o)=1$,
$X(b)=0$. The transverse difference was initially strictly above
one, since otherwise interpolation would suffice. Hence the old
height difference was at most one and tends to one. The old
height alternative against the actual minimum gives $Y(b)=1$
and $Y(m)=0$ in the limit.

In row $j$ the height derivative at the origin, on the scale $r$,
is $-dX+\nu K Z$ up to a constant, where $\nu=1$ for $j=2$ and
$\nu=-1$ for $j=1$. This follows by differentiating
$R_y=R_z\times R_x$ in the original frame. Thus, by comparison
with the initial height difference,
$$
       \theta(d_*-k)X(m)\ge\epsilon .
$$
In particular $d_*>k$. At the interpolated pose we obtain
$$
     L_d(o)-L_d(b)\ge\epsilon,\qquad L_{d_*}(o)-L_{d_*}(b)\le0 .
$$
Consequently $Y(o)<1$ and $L_k(o)-L_k(b)\ge\epsilon$, proving
(1). For any feasible full coefficient $d'$ the same low pair
gives $d'>k$. For $b'\in I_h$,
$$
 L_{d'}(b')-L_{d'}(b)
   =L_k(b')-L_k(b)+(d'-k)(Y(b')-1)\ge h(k)-L_k(b).
$$
This proves (2). In particular the threshold point cannot be
approached on the face by strictly high inner points.

If any poses of $S$ approach with the opposite slope sign, take
their limiting coefficient $k'$ after division by the absolute
slope in row $j$. For every outer and strictly high inner pair
the opposite inequality gives
$k'\Delta Y-\sigma\Delta Z\le0$. Add it to the full inequality
at $d_*$ and use the two strict height signs. This forces
$k'=-d_*$, so the full inequality is an equality for every such
pair. This contradicts (2) and full feasibility at $b$.
The trace is therefore one-sided. Finally, two opposite full
approaches in a row force equality on **all** pairs by the same
addition, giving the line claimed in the theorem.

The result leaves open the one-sided geometry with two separated
thresholds and two positive-area ends. A dimension or a height
condition on the contact sets alone does not establish an ordinary
passage.

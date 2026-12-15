# A full row with a vertical ray

Use the [selection](SWITCH_SELECTION.md) and hypotheses of
[weak height overlaps](WEAK_HEIGHTS.md). In particular, the
selected full row $i$ has a free low point relative to the whole
marked component $S_0$, and $u=\sigma s_i\ge0$ on the full
label $F$ near $p$. The other row $j$ is partial in this label.
Use the same $v=-k_i,x=k_j,\rho=-\sigma\nu_j$ and signed
coordinate $U$ in row $j$. Assume
$$
               \min_{O_i}Y_i\ \ge\ \max_{I_i}Y_i .               \tag{1}
$$

**Theorem.** These assumptions are incompatible. We derive the forbidden
configuration (1) of [the wider gate test](WIDE_GATE.md) with its outer witnesses.
This extends [the axial fiber reduction](AXIAL_FIBERS.md) to
unbounded ratios of partial tilt to roll, and permits nonaxial
switches. There is no assumption on the positions of contacts
of row $j$.

## Full directions and the two signs of large tilt

The full cone is $v\ge cu$ at $u\ge0$ by (1) and the
[full direction estimates](WEAK_HEIGHTS.md#coordinates-and-the-usable-directions).
We use their disk, with margin proportional to $u+|v|$, and
$v\ge-Cu$, $v\ge cu-o(u)$ for $u>0$ on $F$. The only local
$F$ point with $u=v=0$ is $p$. In particular old sources
in a small closed chart ball with $u+|v|=O(r)$ converge uniformly
to $p$ as $r\downarrow0$ even without a bound on $x/r$.

In row $j$ put $E=B\cap\{Y=0\}$,
$T=\{U(b):X(b)=0,Y(b)=1,b\in B\}$, $O=O_j$, $I_b=I_j$.
There is a threshold coordinate $b$ with
$$
             \rho b> z_0=\min_{m\in E}\rho U(m),                 \tag{2}
$$
and $E$ has positive area. Indeed apply the
[one-label end inequality](END_VARIATION.md) with angular
increments $(du,dv,dx)=(0,1,0)$. The left side is strictly
positive on the disk by the strict difference of heights.
It is also impossible to have $\min_O Y\ge\max_{I_b} Y$.
Otherwise use $(0,1,-D)$ for every $D>0$. The same positive
left side is bounded by the integral of $(1-DX)_+$ on the
end, tending to zero.

There is no finite full direction with $du=1$ in row $j$,
by [weak height overlaps](WEAK_HEIGHTS.md). Consequently
along any nonaxial switches tending to $p$,
$$
                       x>0,\qquad u=o(x).                       \tag{3}
$$
Throughout, axial means $u=x=0$. A bounded ratio would give a
finite direction, and negative $x$ with $u=o(|x|)$ would give
the impossible ordering just proved. In these divisions use
$\sigma s_j=u+\rho vx$, so transverse remainders after the
linear terms are $o(u+|x|)$ even for unbounded $v/(u+|x|)$.

The following alternatives concern all of $F$ in $S_0$.

* If $x<0$, $u=o(|x|)$ occurs on a sequence, there are **no**
  strictly high inner contacts and there is a low outer contact
  in row $j$. Indeed every strictly high inner point would have
  height at most $\min_O Y$ by the compulsory transverse test.
  If any existed this would give the impossible whole ordering.
  Without one the same ordering rules out $\min_O Y\ge1$.
* If $x>0$, $u=o(x)$ occurs on a sequence, $\max_O Y=1$.
  A larger outer height would force the height test for the
  threshold (2). If $v=o(x)$ use $m\in E$ with $X(m)>0$.
  Otherwise take a subsequence with $v$ positive and bounded
  below by a positive multiple of $x$, and use a minimizer in
  (2). In either case the height excess
  $xX(m)+v\rho(b-U(m))+o(x+|v|)$ is positive. The other
  inequality follows from restricted overlap.

We speak of a negative or positive tail when the corresponding
sequence exists. In the absence of one the corresponding
one-sided ratio bound holds locally, including at $u=0$.

## A finite direction for the adverse thresholds

We claim that some finite $d_0$ satisfies
$$
 U(o)-U(b)+d_0(Y(o)-Y(b))\le0                                   \tag{4}
$$
for all $o\in O$ and all strictly high inner points and
thresholds satisfying (2). A threshold is identified with its
coordinate in $T$.

Suppose not. For any fixed $K$, at punctured $F$ points with
$x\le Ku$ and $u+|x|>0$ one has $|v|=O_K(u+|x|)$. Otherwise
take a sequence with $v/(u+|x|)\to+\infty$. At a limiting finite
ratio $x/u$, all the tests in (4) are compulsory to first order
by the positive response in (2), a contradiction. At a limiting
ratio $-\infty$, including $u=0,x<0$, a low outer point exists.
It forces the height test for (2), again a contradiction.

Choose $m_1\in E$ with $X(m_1)>0$ and fix
$K>1+\max(0,-c)/X(m_1)$. No sequence in the punctured $F$
has $x=Ku$, $u>0$, tending to $p$. In fact a limiting
$W=v/u\ge c$ exists after extraction. The strictly high pairs
in (4) satisfy their inequalities. A threshold violating (4)
against an outer point would require
$$
              K X(m)+W\rho(b-U(m))\le0\qquad (m\in E).
$$
A minimizer in (2) forces $W\le0$, and $m_1$ gives a contradiction.

Every sufficiently near point of $S'\setminus P$ therefore
has $x>Ku$. Otherwise its shrinking punctured $F$ component
would have to leave $x<Ku$ to meet a switch by (3). It cannot
reach the axis in the closure of this side by the bound on $v$,
and the other crossing has just been excluded. This works for
every sufficiently large fixed $K$, so uniformly on this part
$x>0$, $u=o(x)$. The same conclusion holds on its closure
off the axis. On that closure an axial point near $p$ causes
no difficulty.

Here is a direct comparison giving the contradiction. Use just
the closure in $S'$ of $S'\setminus P$ for the old $F$ set, and
keep $S'\cap P$. In the chart remove the relative interior
given by $u<r,v<r,x<Nr$ from this $F$ set, for a large fixed
$N$. In its closed band $u=o(r)$ and $v\ge-o(r)$, so there is
no $u=r$ edge. At $x\ge Nr$, $u\le r$ raise $v$ to
$\max(v,r)$, attaching at $u=r$ by the segment from the old
value. Include that same interpolation in $P$ at changed switches.
This changes the partial transverse form by $o(r)$ and preserves
the full test to $o(r)$ by (1). Pay the height change, including
on all interpolations, by [cutting the exposed end](EXPOSED_END.md).
The cost multiplier is independent of $N$. On $x=Nr$ a changed
point of the band now has $v=r$. Join these points and the
$v=r$ edge to the axis by multiplying $u,x$ by $\lambda\in[0,1]$
at fixed $v=r$. The full row remains in its cone to $o(r)$.
On this last segment a transverse failure of order $r$ implies
a failure of order $r$ at the old source by linearity and
the base width. A possible height failure must therefore have
limiting $X(b)=0,Y(b)=1,Y(m)=0$. Decreasing $x$ does not
increase the height excess to first order since $X(m)\ge0$.
The change in $v$ was already paid. This proves the gate check.

Join the axis point and all central switches radially to $p$
in $P$. Both widths on the old material hold to $o(r)$ there
by interpolation. The added disk uses the low alternative in
$P$. All attachments over the central part are now connected
through $p$, and at the other seams the image fibers are
connected. This is a connected replacement by the
[component rule](SWITCH_BARRIERS.md#replacement-rule).
The disk gain at thickness proportional to $r$ exceeds the
price by choosing $N$ sufficiently large. Scaling out the
$o(r)$ error contradicts maximality, proving (4).

## What remains at finite ratios

There is no direction (4) satisfying **all** thresholds and
strictly high inner contacts. Indeed if nonaxial switches
accumulate, (3) implies $\max_O Y\le\min_{I_b}Y$. Restricted
overlap forces $\min_{I_b}Y\ge1$, so that direction would
be full. Otherwise use the
[axial direction theorem](AXIAL_DIRECTION.md).
For $\rho=-1$ the least threshold satisfies (2), already
giving the forbidden direction. Thus $\rho=1$. Use
$$
 t=\min_E U,\quad L=\min T,\quad
 H_0=\min\overline{T\cap(t,1]},\quad
 h(k)=\max_{o\in O}(U(o)-a_ok),\quad a_o=1-Y(o).
$$
Here $L\le t$. For each sufficiently large $N$ minimize $h$
at $d$ in the compact interval $D$ of (4) for the **strictly
high** points alone, intersected with $[-N,N]$. Thus
$$
                 L<h(d)\le H_0 .                                \tag{5}
$$
All finite limiting ratios on $F$ in this range belong to $D$.
With a positive tail we can use $d=N$, since $h$ is nonincreasing
and $[d_0,N]\subset D$. With a negative tail there are no
high tests to consider, and $h(k)\to\infty$ as $k\to-\infty$.
When a tail is absent take $N$ sufficiently larger than the
corresponding ratio bound. We next extend the two cuts of
[the bounded case](AXIAL_FIBERS.md), specifying the attachments,
prices and all changes in the comparisons.

## The first cut

Set $m_0=2+|c|$. If the negative tail is present put
$a_*=\max a_o>0$, $D_*=4/a_*$. Otherwise take $D_*=0$.
In the small chart use the old central band
$$
      u\le r,\quad v\le B_0r,\quad D_*(u-r)-Nr\le x\le Nr .      \tag{6}
$$
Choose $N$ large before choosing $B_0$. With both a missing
tail and a zero tilt the bounds allow $u=0$. A missing tail
has no corresponding seam. The exterior $v\ge B_0r$ is unchanged
except for the attachments below. On either lateral exterior at
$u\le r$ use
$$
                    v'=\max(v,m_0r)                             \tag{7}
$$
at fixed $u,x$. Join to the old value at $u=r$, and at
every changed switch in $P$. At a switch the two transverse
tests on the old body hold to $o(r)$ throughout these segments.
On $F$ the full row holds to $o(r)$ and the partial transverse
increments are $o(r)$. Use the exposed end cut for changes of
size $(m_0+C+D_*+2)r$ at the lateral sources. Their $|x|$ is
at least $Nr$, and the cost can be made arbitrarily small
compared to $r$ by choosing $N$ large.

On the positive seam, after (7), multiply $u,x$ by $\lambda$
at fixed $v'$. This gives an axial attachment with disk margin,
as in the proof of (4). At the upper edge $v=B_0r$ use the
same scaling at fixed $v$, now paying also for the possible
increase in $x$ from a negative value. The
[upper edge comparison](AXIAL_FIBERS.md#a-horizontal-cut-with-one-more-boundary)
applies with a constant bounding $|x|/r$, for example $N+D_*+1$,
in place of $C$. Pay by taking $B_0$ large. Include these
segments, including (7) on the positive seam, in the component
used for comparison. They stay in (6) up to the axis.
At central switches join radially to $p$ in $P$, as the whole
band has size $O(r)$. These switches and the two axial
attachments use the common node $(r,B_0r,dr)$ when a rim join
is needed.

On the negative seam after (7) use a segment to
$$
                           (r,v',-Nr).                           \tag{8}
$$
That is, $x$ increases at rate $D_*$ per unit $u$. The
segment respects the full cone to $o(r)$ and keeps the
disk margin. For a possible simultaneous failure of order $r$
the limiting inner point must be on the threshold since
there are no strictly high inner contacts. A maximizing outer
point in the linearized transverse expression there must have
$a_o\ge a_*/2$ for $Na_*>4$. Indeed an outer point at $a_*$
gains at least $Na_*r/2$ over one with $a_o<a_*/2$ in the
$x$ term, losing at most $r$ in the $u$ term. Thus on this
segment the limiting transverse excess of the maximizing pair
has derivative
$$
                    U(o)-b-a_o D_*\le-1
$$
per unit $u$. Any transverse failure of order $r$ at that
inner limit already occurs at the source with at least the
same first-order margin, using the appropriate outer point
there. The old height test applies and the cost was included
in the lateral cut. These conclusions include the endpoints.
In these comparisons the error in maximizing a support over
the fixed outer face is $o(r)$ uniformly for $|x|+u=O(r)$.
This follows by taking limits of actual maximizers and using
$X\le1$.

The endpoints for the horizontal interval proof are the actual
$u=r$ endpoints, (8) on the left and the common node as needed.
At intersections include all applicable joins. At the leftmost
corner $u=r$ the two endpoint tilts are connected by (7).
The lower trial tilt is $cr$, the upper $B_0r$.
The [node comparison](AXIAL_FIBERS.md#a-horizontal-cut-with-one-more-boundary)
still works with $N+D_*+1$ bounding the normalized horizontal
coordinates. In comparing to (8) one can use the actual source
for the height inequality. A positive transverse margin at
the node is inherited at (8) by minimality of $h(d)$ and then
at the source by the negative seam comparison. The cut near
$t$ and the cut at $v\ge B_0r/2$ use that original source.
Their depth multipliers depend on $N,D_*$ and are fixed before
choosing the strip width and then $B_0$. As there, the change
in $v$ at the node is favorable for all limiting threshold
coordinates below $h(d)$. These estimates are also valid when
the node is joined to the axis.

Here are the details for the
[separations and mixed pair](AXIAL_FIBERS.md#the-contacts-forced-by-the-horizontal-cut).

* A failed fiber of fixed positive tolerance in units of $r$
  occurs for every sufficiently small $r$ by the disk comparison.
  On $u=r$ the endpoint ratios are in $[-N,N]$ and all their
  limits are in $D$. In particular the artificial left endpoint
  requires no high tests. A failure to the right of the minimizer
  must have an actual right endpoint and is excluded by the
  same height comparison. The same is true at equality of
  support values using the node comparison. On the left the
  possible new left endpoint is (8), which is the least
  coordinate. The one or two transverse failures transfer to
  that endpoint, and the height average there gives
  $\bar\beta>0$. For a moving separation it suffices that all
  the height inequalities hold at its **original source**. In
  fact a transverse failure against a moving inner point at
  (8) forces one against the same point at the source by the
  maximizing-pair argument above. The height zero graph is
  strictly below all the selected transverse graphs throughout
  the band in the separating case. Hence the source lies on
  the required side, even if the maximizing outer point changes.
  The right side uses an actual endpoint, a switch or one of
  the axial attachments. All the relevant tests hold to $o(r)$
  along the attachments against the survivors.
* In a fixed separation one needs the limiting low outer
  point of the failure itself. At the old negative seam this
  point gives a strict transverse failure for each selected
  fixed threshold as well. In detail its coefficient
  $A_l=(U(o)-b_l)/a_o$ exceeds the intermediate ratio by a
  fixed positive amount, hence exceeds $-N$ strictly. At
  $u>0$ the original seam ratio is at most $-N$ and
  $-x\ge Nr$. The positive margin in units of $r$ follows
  by compactness after division by $r$, also at $u=0$.
  Thus the original left point belongs to $S'\setminus P$.
  For a positive height response use
  [the crossing estimate](WEAK_HEIGHTS.md#the-two-separations-with-a-vertical-ray)
  $|v|=O(u+|x|)$ on the entire side $x\le ku$ of a fixed
  strict failure, away from the axis. The other end of its
  shrinking component is a switch. Those off the axis have
  $x>ku$ by (3), and a component avoiding $p$ cannot reach
  the axis from this side. Thus all the finite crossings used
  in the bounded proof still exist. For a single nonpositive
  response, use the original left source with its original
  strip and large-$v$ prices as for the node, replacing the
  bound on $|x|/r$ as above.
* This proves (7) and (8) of the bounded proof, namely
  $b_+<U(o)\le b_-$ for a low outer point, $b_+\le t<b_-$,
  and $U\le H_0$ at every low outer point. The horizontal
  proof uses opposite signs of the responses and positive
  end area at finite positive crossings. None of these uses
  the ratio away from a crossing. For the original left source
  at each scale we have, with some fixed $c_2>0$,
  $$
       x\le-c_2r,\qquad
       h_u(x):=\max_O(uU(o)-a_o x)\ge uH_0+c_2r .
  $$
  At a negative seam this follows already from $Na_*>4$,
  and otherwise it is the upper transverse failure as before.
  Applying [the uniform profile estimate](WEAK_HEIGHTS.md#the-mixed-pair-and-the-original-end)
  with $H_0$ in place of $U_O$ gives (9) of the bounded proof.
  Indeed $u\le r$ and $|x|+|v|=O(r)$, and the estimate uses
  only these inequalities and the two strict margins.

This supplies all the bracketing and outer witnesses required
by the wider gate test, as well as a low outer point and a
positive $a_*$ even if there was no negative tail.

## The second cut

Suppose (1) of the wider gate test fails at all interior
threshold contacts with $L<b<H_0$. Use $k_H,q_H,p_1,\Delta$
of [the second cut](AXIAL_FIBERS.md#the-second-cut), with
$a_*=\max_O a_o$ and the same homogeneous formulas at $u=0$.
In particular
$$
       q_H=\max(0,\sup_{a_o>0}(u(U(o)-H)-a_o x)),\quad
       p_1=\Delta u+q_{H_0},\qquad \Delta=H_0-L.
$$
On the local part of $F$ take
$$
        p_1\le R,\quad x\le Nr,\quad v\le B_0r+Ku,\qquad
                         r=R/\Delta .                            \tag{9}
$$
The constants are chosen anew. We detail the joins in order
to control the end prices also as $u/r$ goes to zero.

On $p_1=R$ the curved part extends to $u=0,x=-R/a_*$. The
same coordinate order and formulas apply. In (9) one has
$-a_*x\le q_{H_0}+u$, so $|x|=O(r)$. Use a small fixed
$s=\gamma R$ with $s<r/2$, $\gamma<1/4$. If there is no
negative tail, choose $\gamma$ so that $p_1\ge R$ implies
$u>s$ on $F$, by its lower ratio bound. Otherwise the
following operation provides all left attachments at $u\ge s$.

On $p_1\ge R$ with $u\le s$, raise $v$ to
$\max(v,m_0s)$, including the segment at $u=s$.
Here $-x\ge (1-\gamma)R/a_*$, so (3) excludes switches.
Only on the seam $p_1=R$, after this raise, increase $u$
to $s$ at fixed raised tilt, following
$$
              x=\phi(u,R)=\sup_{a_o>0}\frac{u(U(o)-L)-R}{a_o}.
$$
This function has Lipschitz constant $2/a_*$ here by the
[negative tilt estimate](NEGATIVE_TAIL.md#a-curved-boundary-reaching-zero-slope).
On the seam the transverse depth at every limiting threshold
$b$ is $R-(b-L)u$, before subtracting the moving $X$ offset,
hence does not increase. The maximizing point is low for
$u\le s$ by the estimate on $x$ and small $\gamma$.
There are no strictly high inner contacts in this case.
The full cone and positive disk margin hold along the changed
seam. Pay for these changes with an exposed end cut of fixed
depth multiplier times $s$, independent of $\gamma$. Its
price is arbitrarily small compared with $s$ by choosing
$\gamma$ small, since the horizontal coefficient has length
at least $(1-\gamma)s/(2a_*\gamma)$ at each source needing
a change. If the starting tilt already exceeds the central
upper edge, no seam attachment to the interval proof is needed.
For clarity, use the seam segment in $u$ only for sources in
(9), so the changed $v$ stays below the new upper trial bound
when $K\ge0$ and $B_0>m_0$.

Next choose $N$ large, in particular beyond all the finite
bounds used when a tail is absent, beyond $|d_0|+1$ and
larger than $2+1/a_*$. Choose $d$ for this $N$ as in (5).
The inequalities $k_H\le\min(0,d)$ are unchanged, by (5)
and the bound on low outer points. On $x\ge Nr$, $u\le r$
use (7) with the same joins at switches and $u=r$. This
region has $q_{H_0}=0$. Pay for (7) as before, choosing $N$
large enough compared to the gain at scale $s$. On the
positive seam use the axial segment after (7). To stay
below the upper edge when scaling $u,x$ by $\lambda$, one
may have to reduce the tilt. Specifically use
$$
                  \min(v',B_0r+K\lambda u).
$$
Whenever this reduction occurs, the original source had
$v\ge B_0r$ and its $O(Kr)$ change in height is paid by
the large-$v$ cut below. The same transverse argument applies,
since the $v$ coefficient vanishes to first order. This
whole attachment has $q_H=0$ for $H\ge H_0$.

On the upper edge use (11) of the bounded proof, with the
same check by scaling to the axis. In intersections include
both attachments. Again use radial joins for the old switches
and the axis points in $P$. In particular (3) gives $q_H=0$
at all sufficiently close switches since $U(o)\le H_0$
for low outer points. The other main attachments use the
common node $(r,(B_0+K)r,dr)$ when a rim comparison is needed.
After the negative seam operation every required endpoint
on the ordered boundary has $u\ge s$. At a lifted endpoint
the projected trial bounds $cu\le v\le B_0r+Ku$ hold up to
$o(R)$ since $m_0>\max(0,c)$. The prescription at $u=s$
includes the original endpoint if there are two tilt values.
In both cuts the graphs and intersections used here are
closed and compact. This follows by using closed bands
inside a fixed chart, and the unchanged sets outside the
chart. All changed sources approach $p$. The identity at
the large-tilt end of each raise makes it immaterial where
that end is truncated. Thus the connected replacement rule
applies also at intersections of seams.

The rest of the prices are as in the bounded proof. In
choosing $D_2$ use the bound $N+(1+\Delta)/a_*+1$ on
$|x|/r$ instead of the old $C$. Use the central and base
strip at $t$ before choosing $K$ and $B_0$. Choose $K$
larger than the required $W_H$ in (12) of that proof.
The same crossings prove (12) by the estimate on the
entire side of a fixed failure established above, or one
uses the same exceptional strip estimate if $H<t+\delta$.
The original negative left sources in the first cut
justify the crossings at $H_0$. Indeed the margin there
is from a low outer point. For an ordinary endpoint the
maximizing outer point at a limiting ratio with
$h(k)>H_0$ to the left of $d$ is low by (5). For a negative
seam the point at $a_*$ gives the margin. These facts put the
ratios strictly below $k_{H_0}$, allowing $u=0,x<0$.

Pay at sources with $v\ge B_0r/2$ for the upper-edge changes
and any needed reduction on the positive seam, with the
additional strip margin $D_2r$ as before. This costs an
arbitrarily small multiple of $s$ by taking $B_0$ large
last. The cuts together can be kept below half the disk gain
at scale $s$. Use the displacement of the intermediate
thresholds and the record sequence at $L$ as in the bounded
proof. On changes in the exterior with unbounded $|x|/R$,
the extra estimate needed for the displacement is that the
rotation tends to $p$ uniformly at all changed sources.
For a fixed field index this gives an $o(R)$ error in the
linear form increments applied to the displacement, since
its length is $O_n(R)$ and the zero order inner terms improve.
Take the indices to infinity sufficiently slowly as before.

### Checking all possible failures

Use the interval proof over the ordered boundary between the
required positions, starting at $u=s$ if the level reaches
that far. The [straight comparison](AXIAL_FIBERS.md#prices-and-the-straight-part)
applies with the new constants. If there are high inner
points there is no negative tail, and all limiting ratios
at the actual endpoints and node are in $D$, hence also
all intermediate ones. With a negative tail there are no
high tests to check, including at finite ratios less than
$-N$. Below $k_{H_0}$ every maximizing outer point is low,
since $h(k)>H_0$ there and (5) holds. The straight positions
have $k\ge k_{H_0}\ge-1/a_*>-N$.

For a curved failure the moving transverse depths transfer
to the original left source even before its lift. If the
right endpoint was lifted from $u<s$, both endpoints have
the same ordered position, in which case the interval fiber
alone connects them. In particular we can omit this lift
from the old comparison component. For quadrant separation
the original left source has no larger $u$ and all required
height inequalities. For comparison with equal $q_H$ the
original left source has at least the required $q_H$. On
the right use an actual endpoint, a switch, a positive
seam source with $q_H=0$, or the segment down from the
upper edge. Thus the old point with matching positive
$q_H$ needs to be taken only in the original component
or on its upper-edge segments. Both uses include the case
$u=0,x<0$. For a comparison depth
$\tau=(H-L)u+q_H$ one has
$$
             |x|\le(q_H+u)/a_*,\qquad u+|x|=O(\tau)
$$
because a positive $q_H$ requires $x<0$. At a fixed positive
fraction below depth $\tau$ the transverse error for the
lower profile is $o(\tau)$ by $\sigma s_j=u+\rho vx$.
On an upper-edge segment both $\tau$ and $u,x$ have scaled
by the same factor from the original source. Thus strict
failure at that fraction holds at the source even when
$\tau/R\to0$. At $u=0$ the homogeneous maximum is
$-a_*x$ and the same estimate holds. This verifies the
only use of bounded negative ratios in the small-depth
argument. The two inequalities for $W_H$, the comparison
of heights against the same survivors and the quadrant
separation now apply exactly as in the
[matching argument](AXIAL_FIBERS.md#matching-a-curved-position).
They exclude the necessary empty fiber. This completes the
exclusion.

## Consequence for the remaining directions

By the wider gate exclusion, a selected full row
with a free low point and a one-sided slope must have
$\min_{O_i}Y_i<\max_{I_i}Y_i$. Its other strict height sign
is supplied by the free point. Thus $u>0$, $|v|\le C u$
off $p$ on the local $F$. Every sequence of switches tending
to $p$ has $u=o(|x|)$ by weak height overlaps. On the
[boundary of the full label of row j](SWITCH_BOUNDARY.md)
there is a subsequence with the two extreme heights in row
$j$ equal to one. This gives an ordering of the **whole**
faces of row $j$ with contact at the threshold. This last
configuration is outside (1), as are approaches from both
slope signs and the case without a free low point.

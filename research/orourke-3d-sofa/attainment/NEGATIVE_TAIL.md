# End cuts for unbounded negative tilts

Keep exactly the three assumptions and the selection in
[the whole-face reduction](FULL_HEIGHTS.md). In particular all
height differences in its first assumption use the **whole** inner
face. No bound on the partial tilt ratio is imposed.

**Theorem.** The conclusions (1), (2) of the
[interval argument](SWITCH_FIBERS.md) hold. There is a lower contact
$b<U_O$ on the threshold $X=0,Y=1$ with a material contact on this
line on either side of it and with
$$
             (-A,B_1,0)\in\operatorname{conv}\mathcal N_b,
                 \qquad A>0,\quad B_1>0.                         \tag{1}
$$
Here $\mathcal N_b$ is the set of active inward normals of the
[original walls](THRESHOLD_NORMALS.md), in coordinates $(X,Y,U)$.
In particular the [first gate test](THRESHOLD_GATE.md) and the
[second gate test](PAIRED_GATE.md) apply.

Only the first alternative in the whole-face reduction needs a
proof. Hence assume that $X=0$ has **no** point with $Y>1$, and
that $x/u$ on $F$ is unbounded below. There is a low outer point,
the threshold $T$ is nonempty and $E=\{Y=0\}\cap B$ has positive
area. Keep $u,w,x,D_i,D_j$ from that reduction and $J$ from the
interval argument. Fix $d\in D_j$, $K\in\sigma\nu_j J$. The
switch ratios are bounded. On the positive side we use the
[positive tilt construction](FULL_HEIGHTS.md#large-positive-tilts)
unchanged, taking its seam $x=L_+ r$ beyond every switch and
beyond $|d|r$. If the positive ratios are bounded there is no
positive tail to treat.

## The price of lifting a tail

Put $\beta=\min_E X$. Use a compact inclusion-minimal connected
subset $B'\subset B$ of the same volume, with the old supports
of $B$. Let $s\downarrow0$ and consider any compact family of
source rotations in the shrinking neighborhood of $p$ with
$$
          0\le u\le s,\qquad |w|\le C u,\qquad -x\ge M s .
$$
For fixed $D>0$ impose just the cuts
$$
       J_q(m)\ge\min_B J_q+D s
                   \quad\text{for every source }q,\qquad m\in B',        \tag{2}
$$
where $J_q$ is the original unit height form of row $j$. The
survivors $B_s$ form a nonempty compact connected set. For fixed
$D,C,M$ the loss satisfies
$$
       \limsup_{s\downarrow0}\frac{|B'\setminus B_s|}{s}
                           \le \frac{2D(D+C)}{M}.                 \tag{3}
$$
In particular it is possible to pay for a fixed multiple of $s$
in the height test at all these sources for an arbitrarily small
multiple of $s$ in volume. This does not require $\beta=0$.

Indeed all lost points approach $E$. Compare a lost point $m$
with a fixed point of $E$ having $X=\beta$, at a source cutting
it off. Up to a constant the form is
$Y+|x|X+\sigma\nu_j w U+O(x^2+s^2)$. As $Y(m)\ge0$, we have
$$
           X(m)-\beta\le (D+C)s/|x|+O(|x|+s^2/|x|).
$$
Every limit of lost points therefore has $X$ between $\beta$
and $\beta+(D+C)/M$. Their projections eventually lie in an
arbitrarily small neighborhood of the corresponding strip in
the unit square. On each line of fixed $X,U$ the length lost is
at most $2Ds$, even for a union of cuts, since every axial
derivative is at least $1/2$ and all original tests against the
minima hold. This proves (3). Connectedness follows from
[the simultaneous end cut](END_VARIATION.md#an-end-cut-with-variable-depth):
the inward field on $E\cap B'$ increases all these forms, and
the fixed small displacement used there moves the whole set
above all cut levels. Each survivor remains in the set on its
way to the connected image. The free disk is retained.

For any change of source coordinates by at most $C' s$ use a
fixed $D$ greater than the uniform Lipschitz cost of the height
differences. In particular if an original point $b'\in B$ used
the height alternative at a source against all of $B$, it can
still use that alternative against **all of $B_s$** after this
change. We need only protect transverse tests originally satisfied,
or show that a new positive transverse margin implies an old
failure. The value of $D$ can be fixed before choosing $M$ when
$C'$ does not depend on $M$.

## A straight boundary with a shifted endpoint

Use $s=r$. For a large constant $N$ take the negative tail of
the band to be
$$
               0\le u\le r,\qquad x\le du-Nr .
$$
Choose $N$ larger than the switch ratio bound plus $2|d|+1$.
Replace the tail by its continuous image under
$$
                  (u,w,x)\mapsto (r,w+K(r-u),x+d(r-u)).          \tag{4}
$$
The entire seam maps to $x'=(d-N)r$, and the old rim is fixed.
Use (2) with the tail as source family and $M=N-|d|$. The
transverse test when originally satisfied persists to $o(r)$
by $d\in D_j$ and the increment formula (1) of the whole-face
reduction. The other alternative is protected by (2). The full
row holds to $o(r)$, with its tilt ratio tending uniformly to
$\sigma\nu_j J$ in distance. Indeed it is the convex interpolation
of the old ratio and $K$. All bounds on the size of the increments
are independent of $N$. Take $N$ large enough that (3) costs less
than half the available linear disk gain.

Use the [component rule](SWITCH_BARRIERS.md#replacement-rule)
on the compact central part
$$
        0\le u\le r,\qquad du-Nr\le x\le L_+ r
$$
inside the old local $S'\cap F$. On the positive seam use the
common node as in [the whole-face reduction](FULL_HEIGHTS.md#the-remaining-central-part).
On the negative seam use the **images** (4) as additional rim
endpoints of the component. Thus their common first and third
coordinates are $r,(d-N)r$. Join all the rim endpoints of a
component in pairs, also to the full node if the component meets
a switch or the positive seam. Keep the original switches in $P$
and use the old radial joins. Every component meets one of the
closed attachment sets by clopen separation. The networks have
closed incidence by compact projection. At overlaps use both
networks, which meet at the prescribed images. This gives exactly
the connected replacement of the component rule if the joins pass.

In the interval tests (3) of [the interval proof](SWITCH_FIBERS.md)
use $o',b'\in B$ and **only** $m'\in B_s$. This sufficient system
has closed graph and interval fibers in $W\in J$. All endpoints
project to $J$ at cost $o(r)$, by the preceding checks. The disk
still works with both rows as in the whole-face reduction. Hence
some required interval has an empty fiber at fixed tolerance
$\eta r$, $\eta>0$, for all sufficiently small $r$. Otherwise
a sequence with error $o(r)$ contradicts maximality, even after
the cut and the scaling.

Here are the details for extending the
[two-test proof](SWITCH_FIBERS.md#at-most-two-triples).

* The right endpoint comparison for $\xi>d$ uses an actual rim
  point. A negative seam endpoint is at the least possible
  coordinate $d-N$, and cannot be such a right endpoint.
  The comparison for $\xi<d$ uses the left rim endpoint, which
  may now be a seam image. All selected tests with a positive
  transverse margin there use height against $B_s$. The limiting
  inner and height witnesses are on $T$ and $E$, respectively,
  by this comparison and the common positive height failure.
  The outer witness has $a=1-Y(o)>0$. The averaged coefficient
  $\bar\beta$ of $x$ is strictly positive by the same comparison
  at $u=r$, using the projected endpoint.
* On the original central part all three coordinates are $O(r)$.
  Each moving lower graph is $T_l(u)=A_lu-Q_l/a$, with
  $A_l=(U(o)-U(b_l))/a\le d$ and $Q_l\ge0$ as in that proof.
  At an original left seam point the gap $T_l(u)-x$ is at least
  $T_l(r)-(d-N)r$, because $x=du-Nr$. Thus it has all the
  transverse failures by a fixed positive multiple of $r$.
  It uses the old height tests and belongs to $S'\setminus P$.
  Its original $u$ is positive. A right endpoint strictly past
  an empty coordinate cannot come from this seam. Switches and
  positive seam points are on the upper side of the separating
  graph as before.
* Consequently if every $A_l\le D_0$, with $D_0$ the slope
  called $D$ in the [separating tests](SWITCH_FIBERS.md#when-the-two-tests-separate),
  the moving separation works on the actual central component.
  If every $A_l>D_0$, the original left endpoint has
  $x/u\le D_0+o(1)$ for bounded ratios, using the fixed limiting
  triples, and is already below the excluded ratio for ratios
  tending to $-\infty$. At the excluded finite ratio the fixed
  tests have error $O(u^2)$ on its original punctured component
  in $F$. The component goes to a switch by selection, which is
  again impossible.

This leaves the mixed pair $A_-\le0<A_+$ with $d\ge A_+$,
also for every other full direction in $D_j$. The end argument
of [the interval proof](SWITCH_FIBERS.md#the-position-of-the-end)
uses fixed crossings on the old components and all of $E$.
It gives its conclusions (1), (2), including the ordering
$b_+<U_O\le b_-$. For the case $A_-=0$ the crossing from below
is still available. The seam source has ratio at most $d-N$.

## A uniform profile estimate

Write $h(k)=\max_{o\in O_j}(U(o)-a_o k)$ with $a_o=1-Y(o)$,
and use $h_u(x)=\max_{o\in O_j}(u U(o)-a_o x)$ including $u=0$.
At every small $r$ there is an **original** left endpoint
in $S'\setminus P$ with
$$
   0<u\le r,\quad |x|\le C_N r,\quad
       h_u(x)-u U_O\ge c r,\qquad x\le-c r                      \tag{5}
$$
for some $c>0$. Indeed on any failing sequence use the preceding
mixed pair with upper contact $b_-$, its transverse margin and
$Q_-\ge0$. The margin holds at the actual source even in the
seam case. Since $a_o\in(0,1]$ and $U(o)\le U_O$, it also
forces the last inequality. Taking a smaller fixed $c$ gives
(5) by contradiction.

A moving point with $X\le cr/4$, $U\le U_O+c/4$, $Y\ge1$
has limiting height one, by the absence of higher inner points.
Its transverse excess at (5) is at least $cr/2+o(r)$, using
the old outer face. Its height excess against any fixed end
point is therefore nonpositive. This gives $Y-1\le C'_N r$.
It proves the [uniform profile bound](THRESHOLD_PROFILES.md#uniform-bounds-and-the-end-plane)
for all lower contacts. The crossing argument there gives
$U(m)\ge b$ for all $m\in E$ and all lower contacts $b$.
The inequalities (5), (6) of that proof also hold. At a left
sequence with limiting ratio $-\infty$ use every finite
intermediate ratio below $\min D_j$ before taking limits. In
particular the smallest upper contact $H_0$ admits (6) there,
since the transverse margin for the upper member of the mixed
pair in (5) gives ratios strictly below $k_{H_0}$.

## A curved boundary reaching zero slope

Let $L=\min T$ in the coordinate $U$, so that $L<U_O\le H_0$.
Put $\Delta=H_0-L$ and $a=\max_{O_j}a_o>0$. Define, also at $u=0$,
$$
 q_H=\max(0,\sup_{a_o>0}(u(U(o)-H)-a_o x)),\qquad
 p_1=\Delta u+q_{H_0}.
$$
Take the central band $p_1\le R$, with the usual positive seam at
$x=L_+ r$, $r=R/\Delta$. All coordinates there are $O(R)$ since
$-a x\le q_{H_0}+u$. Its rim $p_1=R$ is the same ordered curve
and straight part as in [the original cut](THRESHOLD_LEVELS.md#the-two-regimes),
now extended to $(u,x)=(0,-R/a)$.

Choose a small fixed $\gamma>0$ and set $s=\gamma R$. We lift
**outside** the band where $p_1\ge R$ and $0\le u\le s$.
For these points $p_1=t\ge R$ and $q_{H_0}>0$, so
$$
         x=\phi(u,t)=\sup_{a_o>0}\frac{u(U(o)-L)-t}{a_o}.
$$
For $0\le u\le s$ take $\gamma<1/4$ and $\Delta\gamma<1/2$.
The supremum can be restricted to $a_o\ge a/2$: smaller
denominators give values below $-2(1-\gamma)t/a$, while a
maximal denominator gives at least $-(1+\gamma)t/a$.
Thus $\phi$ is continuous and $2/a$-Lipschitz in $u$, and
$-x\ge(1-\gamma)t/a$. Set
$$
 u'=s,\qquad w'=w+K(s-u),\qquad
 x'=\begin{cases}
     \phi(s,t) & R\le t\le 2R,\\
     x+d(s-u) & t\ge 3R .
     \end{cases}                                                 \tag{6}
$$
Between $2R$ and $3R$ interpolate linearly in $t/R$ between
the two formulas, evaluated at the given source. The map is
continuous and fixes $u=s$. Its coordinate changes are bounded
by $C's$ independently of $\gamma$. Use the cuts (2) for these
sources, now with $M=(1-\gamma)/(a\gamma)$. By (3) choose
$\gamma$ so small that the loss is less than half the disk gain
at thickness proportional to $s$. This choice is made **before**
choosing the error tolerance or the sequence of $R$.

For the shift by $d$ the transverse comparison is the one for
(4). For $t\le3R$ all coordinates are $O(R)$. A new gate failure
by order $R$ must have a limiting inner point on $T$, since
$X=0$ has no strictly high contact. Denote its coordinate by $b$.
At the old and the $\phi$ pose the worst transverse excess is
respectively
$$
        t-(b-L)u-X(b')+o(R),\qquad
        t-(b-L)s-X(b')+o(R) .                                   \tag{7}
$$
Here $b'$ is the moving point. Indeed the positive $q_{H_0}$
comes from $a_o>0$, and points with $a_o\le0$ give no larger
value since $x<0$ and $U(o)\le H_0$. Compactness gives the
same first-order maximum over all of $B$. As $b\ge L$, the
second excess cannot exceed the first to order $R$. The same
protection holds for the interpolation by convexity of the
linearized maximum. Therefore a new transverse failure by order
$R$ implies an original failure. The height cut pays for (6).
The full row has the same convexity check as for (4).

On $p_1=R$ use the lifted endpoints of (6) for $u\le s$, all at
the same boundary position $(s,\phi(s,R))$. The other endpoints
are unchanged. These replacements preserve the order, collapsing
only an initial interval of the curved part. The component rule
uses these endpoints, with the positive seam as before. A
switch is outside the lifted part since its ratio approaches
$D_j\subset(0,\infty)$. Switches inside the band use the
unchanged radial joins. The exterior part $p_1\ge R$ that needs
a lift lies in a shrinking chart neighborhood since $u\le s$.
Thus there is no discontinuity at the chart boundary. Every
new $F$ pose used on the rim or in the exterior lift has
$u\ge s$. All other retained local $F$ poses also have $u\ge s$.
The full disk margin is therefore at least a constant times $s$.

## Excluding the case where only the least lower contact can be blocked

Suppose (1) fails at every lower contact except possibly $L$.
Use the [displacement](THRESHOLD_NORMALS.md#a-displacement-of-a-thin-set)
on the survivors of (2), with the cutoffs and vector fields
defined on the original $B$. The profile bound proved above
is the one needed for the box of thickness $O(R)$ in $X,Y-1$.
The displacement increases $X$ and decreases $Y$, losing at
most $O(R^2)$ in volume. The disk and the end cuts are away
from its support. Include the shifted exterior in the wall
check. Its rotations converge uniformly to $p$, so the
displacement increases either inner excess there by at most
$o_n(R)$ for fixed field index $n$, by the signs of the zero
order changes. Full and outer bounds are checked using the
unconditional tests at $p$, with error $O(\tau R)+o_n(R)$
as in the displacement proof. For height witnesses we use
the survivors **before** displacement, allowing the separate
support error. Equivalently, near the end the displacement
vanishes, and away from the end there is strict height slack
as a minimizing witness.

Choose the tolerance $\epsilon R$ and then $\tau$ sufficiently
small relative to the remaining gain proportional to $\gamma R$.
Use the record sequence (7) in the
[profile proof](THRESHOLD_PROFILES.md#choosing-one-comparison-depth)
for $L$, with $n$ increasing sufficiently slowly as in the
displacement proof. Use the displaced inner points, original
outer witnesses and surviving height witnesses in the closed
interval graphs. At old or lifted endpoints the projected tilt
works to $o(R)$ in these gate tests by (6), (7) and the signs
of the displacement. Unless an empty fiber occurs at tolerance
$\epsilon R$, the connected replacement, followed by the common
scaling, contradicts maximality.

Take the failing triples at an empty fiber. Their preimages have
the same margins up to $o(R)$ and every lower limit must be $L$
by exhaustion of the patches in the displacement proof. The
[curved and straight comparisons](THRESHOLD_PROFILES.md#the-curved-part)
now apply with the following details about the new endpoints.

1. For $H\ge H_0$, on the curved rim $q_H=(R-(H-L)u)_+$.
   At an original endpoint before lifting this is at least the
   new value. If both endpoints were lifted they are at the
   same position and the interval fiber joins them. Otherwise
   a lifted endpoint is the left one. For each intervening
   positive $q_H$ there is still an **old** point of the band
   component at that value, since the right endpoint is unchanged
   or one uses a switch or positive seam with $q_H=0$.
   Its $u$ is at most the intervening $u'$, by
   $p_1=(H-L)u+q_H$. For these old points the formula for the
   change of $x$ in (9) of the profile proof is valid even as
   $u/R\to0$.
2. With one upper limit $H$, its transverse margin implies
   $q_H\ge c'R$ at the intervening point for some $c'>0$.
   Thus the ratio at the actual left endpoint limits strictly
   below $k_H$, possibly to $-\infty$. With no upper limit
   use $H_0$. In the comparison for $L$ the old depth
   $(H-L)u+q_H$ can be small. On the negative part the
   linearization error is $o(u+|x|)$, and
   $a|x|\le q_H+u$ for $x<0$. Thus the error is little-oh of
   the old depth, which suffices for the strict transverse
   test at a fixed fraction of that depth. The height estimate
   for the moving witness uses the original fixed end point
   in the old inequality. This gives the same upper limit
   $\epsilon/4$ for the new averaged height excess divided by
   $R$, including for displaced points.
3. For two upper limits the [quadrant separation](LOW_THRESHOLD.md#two-upper-points)
   uses the original left endpoint. Both transverse margins
   persist there by (7) and monotonicity of the two depths
   since $H\ge L$. Its $u$ is smaller than the intervening
   level, while the right endpoint is unchanged or the old
   component meets a switch or positive seam. The separating
   inequalities on the central part have errors $o(R)$ since
   $|x|=O(R)$ there. As in the displacement proof the weights
   cancel the tilt coefficient on preimages up to $o(1)$.
4. A straight left endpoint reached through the curved part is
   covered by closedness with tolerance $\epsilon R/3$. A
   straight failure below $d$ at $\max J$ can only have the
   limit $L$. The actual starting point, even if lifted, has
   transverse depth $R$ at $L$ when on the curved rim. Thus
   it has the strict transverse failure on the preimage in
   the single-test separation. If its ratio tends to $-\infty$
   the finite excluded ratio is still between it and the
   switches. In the moving separation its original $u,x$
   are used. Above $d$ the actual right endpoint comparison
   is unchanged.

This excludes the empty fiber, proving (1) at a lower contact
strictly above $L$. It has $L$ on one side and $H_0$ on the
other. The last paragraph of [the whole-face reduction](FULL_HEIGHTS.md)
checks the gate hypotheses in the absence of strictly high inner
points. In particular the only geometric use of two lower contacts
in the gate tests is the presence of material on both sides of the
selected one and the full and end inequalities. No oscillation
statement is needed for this step.

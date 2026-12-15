# A one-sided approach with weak height overlaps

Fix a relaxed maximizer. Suppose that there are only finitely many
components above each positive diameter in either label of the
whole marked component, and no finite chain of connected label
pieces between the marks. Take $S_0,S',p,F,P,i,j$ as in the
[whole-face argument](FULL_HEIGHTS.md). The selected label $F$
is full in row $i$ and partial in row $j$.

**Theorem.** Suppose row $i$ has a free low point, and there is
a sign $\sigma$ such that $u=\sigma s_i\ge0$ at all sufficiently
nearby points of $F$ in $S_0$. Then there is **no** finite real
$d$ with
$$
  U(o)-U(b)+d(Y(o)-Y(b))\le0
          \qquad(o\in O_j,\ b\in I_j),\qquad
          U=\sigma Z+(1-\sigma)/2 .                             \tag{1}
$$
The contacts here are on the whole faces of row $j$. In
particular if row $j$ has strict height overlap, all sufficiently
nearby switches must have $s_i=s_j=k_j=0$. The theorem allows $s_i=0$ away from
the switch and does not assume strict height overlap in row $i$.

We prove this by deriving exactly the nonextreme lower contact
tested in [the finite exclusion](PAIRED_GATE.md). We give the
changes needed in the two band arguments since an unbounded
tilt in the **full** row also affects the height alternative.
Throughout the proof suppose (1) holds.

## Coordinates and the usable directions

Put $v=-k_i$, $x=k_j$, $\rho=-\sigma\nu_j$ with
$\nu_1=-1,\nu_2=1$. The first variations of the two excesses
in the partial row, for a triple $o,b,m$, are
$$
  (U(o)-U(b))\,du+(Y(o)-Y(b))\,dx,\qquad
  (X(m)-X(b))\,dx+\rho(U(b)-U(m))\,dv.                           \tag{2}
$$
Use [the row chart](TILTED_ROWS.md#statement-and-coordinates).
On the full row define the closed interval
$$
 I=\{W: W\Delta Y_i\ge\sigma\Delta Z_i
                          \text{ on } O_i\times I_i\} ,
$$
using outer minus inner differences. There is a positive
$\Delta Y_i$ by the free low point and the
[restricted height overlap](../../../results/orourke-3d-sofa/upper/REMOTE_CONTACTS.md#contacts-on-opposite-faces).
Also $(u,v)=(0,0)$ on the local full label is possible only at
$p$ by freeness. By [the vertical exclusion](VERTICAL_APPROACH.md)
the full label has a limiting direction with nonzero $u$
component. Its ratio $v/u$ belongs to $I$, so $I$ has a finite
minimum $c$. Either $I=[c,C]$ with $C$ finite, or $I=[c,\infty)$.
In the former case $|v|\le C' u$ on the local full label.
Indeed boundedness above requires a negative $\Delta Y_i$
and we can use two fixed pairs of opposite height signs.

In both cases $v\ge -C' u$ and $v\ge c u-o(u)$ for $u>0$
locally, and $v>0$ when $u=0$ off $p$. The first estimate follows
from the fixed positive difference by absorbing the quadratic
term when $v<0$. For the second use compactness of bounded
ratios below $c$. Thus a small sector based at the free low
point with $\Delta Y_i<0$, $\sigma\Delta Z_i>0$ and
$|\Delta Y_i|$ sufficiently small relative to $|\Delta Z_i|$
gives a [free disk](SWITCH_SECTION.md#the-material-to-be-gained)
with margin proportional to $u+|v|$. It has this margin also in
the cone $v\in u I$, including the positive vertical ray in the
unbounded case. The comparison uses the strict low alternative
in $P$. Fix a small chart ball missing the marks. Along its rim
in $F$, $u+|v|$ has a positive minimum if the rim is met.

For the last assertion of the theorem, if row $j$ has strict
height overlap, then on switches $|x|\le C''u$. Indeed
$|x|\le C_0|s_j|\le C_0(u+|v x|)$ and we can absorb the last
term. A sequence of switches with $u>0$ would give (1) by
taking a limit of $x/u$. Thus once the theorem is proved all
nearby switches have $u=x=0$ and consequently $s_j=0$.

## A bounded interval of trial tilts

We will use the following construction twice. In the unbounded
case impose an artificial upper edge
$$
                    v\le B_0 r+K u                            \tag{3}
$$
where $K\ge\max(c,0)$ is fixed first and $B_0$ will be taken
large. For $I$ bounded omit that edge. Use the transverse
coordinate $t=x-du$. First take the band
$$
        0\le u\le r,\qquad |t|\le L_1 r,
                    \qquad\text{with (3) if needed}.
$$
Use the old points of $S'\cap F$ in this band in the chart.
The parameters $L_1>|d|+1$, $K,B_0$ are fixed independently
of $r$. The coordinates are all $O(r)$ here.

On $u\le r$ outside the edge $|t|=L_1 r$ take the change
$$
            (u,v,x)\mapsto (r,v+C_0(r-u),x+d(r-u))               \tag{4}
$$
with $C_0=c$. On the exterior of (3) use (4) with $C_0=K$.
On their overlap include all intermediate $C_0$. These changes
need only be made in the chart. To avoid any modification of
its outer rim, in the unbounded case terminate the changes
as soon as $v$ is large as follows.
On the part
$$
                v\ge B_0r+K u
$$
use a multiplier ranging from one at this edge to zero at
$v=B_0 r+K u+r$, and zero beyond. Apply it also to the
$c$ change in the overlap, including the resulting intermediate
segments. Keep all original poses beyond this taper. Thus every
modified source has $u+|v|=O(r)$ and tends uniformly to $p$,
by freeness. In either case allow interpolation from each
original switch to its images in $P$. All switches have both
transverse tests to $o(r)$ throughout this interpolation by
(1), (2) and $C_0\in I$, using increments of size $O(r)$ at
sources tending to $p$. The added disk uses the low alternative
in $P$. At changed $F$ poses the full row is preserved to
$o(r)$ by the same argument. Its disk margin is at least a
fixed multiple of $r$, since $u'=r$ or $v$ is large during
the taper. The constant may be fixed independently of $L_1,K,B_0$
for $B_0$ sufficiently large. The unchanged local $F$ poses
have the same disk margin.

At a changed source the transverse test if originally satisfied
persists to $o(r)$. Use the [exposed end lemma](EXPOSED_END.md)
on both exterior parts, including their edges, to pay for the
changes in height. The $c$ change on $|t|\ge L_1r$ costs a
fixed depth multiplier independent of $L_1,K,B_0$ and
$|x|\ge(L_1-|d|)r$. The $K$ change and the intermediate changes
on $v\ge B_0r+Ku$ cost a multiplier depending on $K$, with
$v\ge B_0r$. Choose $L_1$ first and $B_0$ last to make each
cost less than one eighth of the disk gain.

In the unbounded case we also cut to depth $D_0 r$ in a narrow
neighborhood of the end coordinate
$$
                   z_0=\min_E \rho U .
$$
Use every original source in the central band for this cut,
with a Lipschitz taper equal to one for $|\rho U-z_0|\le2\delta$
and zero beyond $3\delta$. Take $D_0>2(L_1+|d|)+2$ and then
$\delta>0$ so small that the loss is less than one eighth of
the disk gain. Now take $K>1+|d|/\delta+|c|$ and then $B_0$.
This order avoids any circular choice of constants.

## The comparison on the straight boundary

The rim $u=r$ and the images (4) of the other edges are endpoints
for the [component rule](SWITCH_BARRIERS.md#replacement-rule).
At an intersection of edges include the interval of images.
Project the tilt $v/r$ to
$$
                J=I\quad\text{or}\quad J=[c,B_0+K]
$$
in the bounded and unbounded cases respectively. The cost is
$o(r)$, by the full-label estimates and (3). In particular a
point from the sloping edge maps to the upper endpoint of $J$.
The common node is $(r,cr,dr)$. Original central switches use
radial joins in $P$ to $p$ with this node also joined to $p$.
All endpoint sets have closed incidence. Each central component
meets one of the attachment sets by clopen separation. The
interpolating images at seams form connected fibers and meet
the corresponding endpoint sets. These are exactly the checks
for connectedness in the component rule.

Use the interval graph of [the two-test argument](SWITCH_FIBERS.md)
with $v/r\in J$ in place of its tilt ratio and the sign $\rho$
in the height response. Test all original outer and inner points
and only the surviving height witnesses. All endpoint tests
hold to $o(r)$. A failure at fixed tolerance $\eta r$ on some
required join is necessary for every small $r$, or the remaining
disk gain contradicts maximality. For an empty coordinate $\xi=x/r$
the proof comparing to the right endpoint if $\xi>d$ still works
for an image endpoint. It uses only the two tests there, and
an inner limit on the threshold. For this last fact at an image
endpoint an order-$r$ transverse failure implies the same failure
at the original source, hence the height bound against the
original end. In particular $\xi<d$ in the limit.

Use the [one or two selected triples](SWITCH_FIBERS.md#at-most-two-triples)
with a common outer maximizer and their convex weights. Write
$b_l$ for the limiting inner $U$ coordinates, $m_l\in E$ for
the limiting end points, and
$$
 a=1-Y(o)>0,\qquad A_l=(U(o)-b_l)/a,\quad
 \ell_l=\rho(b_l-U(m_l)),\qquad \beta_l=X(m_l).
$$
Thus $A_l\le d$, and $\bar\beta>0$ by comparing the height
average with the left **image** endpoint. A zero limiting
$\ell_l$ may be used alone. With two tests we have
$\ell_1\ell_2<0$ and $\bar\ell=0$. The transverse failures
at the left endpoint persist at its original source because
the increment in (4) uses $d$. At that source the height tests
hold and the point belongs to $S'\setminus P$. At a right
image endpoint the selected height average is strictly positive.
If all selected transverse tests had failed at its old source,
the paid height changes would give the opposite inequality.
Hence some transverse test holds at that source. The common node
corresponds to a switch of the component, which also satisfies
the transverse tests.

## The two separations with a vertical ray

Write $T_l(u)=A_lu-Q_l/a$, $T=\min_l T_l$ with
$Q_l=1-X(o')+X(b'_l)\ge0$, using the moving witnesses.
The averaged height excess on the old central band is at least
$$
                 \bar B+\bar\beta x -\bar\beta D u+b_0 r-o(r).
$$
Here $\bar B$ is the averaged actual initial offset, and
$(D,b_0)$ are as follows.

* For two tests take $(0,0)$.
* For one test with $I$ bounded take
  $D=-\min_{W\in I}\ell W/\beta$, $b_0=0$.
  For $I$ unbounded and $\ell>0$ take $D=-c\ell/\beta$, $b_0=0$.
* For one test with $I$ unbounded and $\ell\le0$ use
  $D=-K\ell/\beta$, $b_0=B_0\ell$, by (3).

At $u=r$ this lower expression without the error is the minimum
over $J$ to $o(r)$, so it is strictly positive by order $r$
at the empty coordinate. All offsets are $O(r)$ as in the
interval argument. If all $A_l\le D$, the moving graph
separation applies without change. Indeed $T$ minus the
height zero graph is nonincreasing with $u$ and has a positive
gap of order $r$ at $r$. The original endpoints lie on opposite
sides by the preceding paragraph, contradicting connectedness.

For the remaining single-test case $A>D$, the bounded case
uses the original fixed-test separation. Here $u>0$ off $p$.
In the unbounded case we detail a crossing observation. Suppose
a fixed threshold point $b$ fails transversely against a low
outer point to first order for $x/u\le k$, with strict inequality
at $k$. In other words $A_b>k$ and $a_b>0$ for this pair.
For $u\ge0$, $x\le ku$, $u+|x|>0$, its first-order margin is
at least a positive multiple of $u+|x|$. This is a valid
comparison even if $v$ dominates: $s_j=\sigma u\pm vx$ so the
transverse remainder is $o(u+|x|)$. If some fixed $m\in E$
has $\rho(b-U(m))>0$, the height test implies
$$
                         |v|=O(u+|x|)                            \tag{5}
$$
there, by (2), $v\ge-C'u$ and absorption of the remainder.

Consider an original left source strictly on this side, in a
shrinking component avoiding $p$ and meeting a switch. This
component must meet $x=ku$ with $u>0$. Indeed in $x<ku$ there
are no switches, and the relative closure of that part cannot
hit $u=x=0$ by (5), since then $v=0$ would give $p$. If no
nonvertical crossing occurred the part would be clopen. At
the crossing $v/u$ is bounded, and every fixed transverse
failure there can be tested in height against every fixed end
point by (2). This observation also holds for several simultaneous
failures if **one** has the indicated positive response.

For $\ell>0$ take $k=(A+D)/2$. The left source is on the
required side: its fixed transverse test fails by order $r$,
and the fixed height bound gives $x/u\le D+o(1)$ for bounded
ratios by (5), or it is already below $k$ when $x/u\to-\infty$
or $u=0$. At a crossing $k\beta+c\ell>0$ is impossible.

For $\ell\le0$ we have $A>D\ge0$. If $\rho U(m)\le z_0+\delta$
the cut at the original left source gives height slack $D_0r$
against the moving survivor. At the trial $v=(B_0+K)r$ the
$\ell v$ term cannot increase to first order, and the $x$ term
increases by at most $2(L_1+|d|)r+o(r)$. This contradicts the
failure at every trial. Otherwise $-\ell<A\beta/K<\delta$,
so $\rho b>z_0$. The point at $z_0$ has strictly positive
response. Use (5) with this extra witness. At any finite
positive $k<A$ with transverse failure it requires a limiting
$v/u\le0$, but the original witness then has
$k\beta+\ell v/u>0$. In particular the actual left source
must be below $k=A/2$. Otherwise it has a finite ratio with
limit in $[A/2,A]$ and a fixed positive transverse margin
in units of $r$, giving the very same contradiction. The
required crossing at $A/2$ is impossible. This treats $\ell=0$
as well.

## The mixed pair and the original end

As in the [interval argument](SWITCH_FIBERS.md#when-the-two-tests-separate)
there remains a possible case with every $A_l>D$ for **two**
tests. Use (5) at any $0<k<\min_l A_l$, since one response
is positive. At the actual left source both fixed transverse
tests fail by order $r$, so their height average forces
$x\le o(r)$, with $x/u\le o(1)$ if the ratio is nonnegative
by (5) and the fixed tests at scale $u$. At a crossing the
average would require $k\bar\beta\le0$, impossible. Thus
$$
                   A_-\le0<A_+\le d .
$$
This gives a strictly positive lower bound on all the full
directions in (1). The original left source has $x\le-c_1r$
for some $c_1>0$ by the transverse failure for $A_-$. We have
$b_+<U(o)\le U_O=\max_{O_j}U$. Also $b_-\ge U_O$, since
otherwise the outer point at $U_O$ is low by (1) and both
fixed tests fail up to a small positive ratio against it.
The preceding crossing and average contradiction applies.
Here and below in the bounded case crossings just use bounded
$v/u$ and the original switches.

The original end has positive area. Otherwise the same band
and replacement construction can be used with the direct lift
(4) throughout $0\le u\le r$, with $C_0=c$, using the same
vertical taper if needed and joining every switch to its image
in $P$. The height cost on the entire band is $o(r)$ by the
[null-end test](EXPOSED_END.md). This gives a volume contradiction
without any interval analysis.

We have $U(m)\ge b$ on $E$ for **every** lower threshold
contact $b<U_O$. Indeed at the mixed pair some end point has
$U(m)>b_+$, by the opposite signs. If another has $U(m)<b$
for some lower $b$, use both fixed thresholds $b_+,b$ at a
small positive ratio against the outer point at $U_O$. Their
responses have opposite signs, so the crossing observation
applies. At the crossing $kX(m)+\rho(b'-U(m))v/u\le0$ is
required for both $b'$ and every end point, in the limit.
The two strict signs force the limiting $v/u$ to be zero,
contradicting positive end area. This proves the assertion.

Finally, at every small $r$ an actual left source has
$$
    0\le u\le r,\qquad |x|+|v|\le C_2r,\qquad x\le-c_2r,
    \qquad h_u(x)\ge u U_O+c_2 r                               \tag{6}
$$
where $h_u(x)=\max_{O_j}(uU(o)+x(Y(o)-1))$. This follows
from the upper contact in the mixed pair and the transverse
margin at the actual source, exactly as in (5) of
[the negative-tilt argument](NEGATIVE_TAIL.md#a-uniform-profile-estimate).
The argument by contradiction with fixed tolerance gives a
single $c_2>0$. Every strictly high inner contact then satisfies
$U\ge U_O+c_2$ by its transverse test at these sources. Indeed
$x<0$ and absence of any such high point is forced if $u=o(r)$.
This proves the same uniform upper bound on lower profiles as
in that argument, including when $u=0$. In particular their
lower rates $\alpha_b$ are finite.

## Crossings needed for the curved boundary

Use $L=\min T$ in the signed coordinate, $H_0$ the least upper
coordinate, $\Delta=H_0-L$ and $a_*=\max_{O_j}(1-Y)>0$.
The only possible exceptional lower point in the displacement
argument will be $L$. Write $\alpha=\alpha_L$ and use $k_H,q_H$
of [the profile argument](THRESHOLD_PROFILES.md#crossings-and-the-lower-rates)
for $H\ge H_0$, allowing $u=0$ in $q_H$ as in
[the extended cut](NEGATIVE_TAIL.md#a-curved-boundary-reaching-zero-slope).
In particular $-1/a_*\le k_H\le0$.

Suppose an actual source in a shrinking punctured component going
to a switch has $x<ku$ for every $k$ sufficiently close to $k_H$
from below along a sequence. We need the inequalities
$$
 \begin{aligned}
 k_H X(m)+W_H\rho(H-U(m))&\le0,\\
 k_H X(m)+W_H\rho(L-U(m))&\le-\alpha(H-L)
                              \qquad(m\in E) .                 \tag{7}
 \end{aligned}
$$
For $H_0$ the required sources always exist by (6). For any such
$H$ these inequalities hold with $W_H\in I$ in each of three cases.

1. The interval $I$ is bounded.
2. There is a vertical ray and $\rho=-1$.
3. There is a vertical ray, $\rho=1$ and $H\ge\min_E U+\delta$
   for a prescribed small $\delta>0$.

In case 1 use the old finite-ratio crossings, and in the other cases
use (5). Indeed at each fixed $k<k_H$ both thresholds fail
transversely against some low outer point. In case 2 take an
end point with $U>L$, available by positive end area. In case 3
take one with $U=\min_E U$. There is a positive response to $v$
of size bounded below uniformly in $H$ for fixed $\delta$.
Consequently at the crossings the limiting $v/u$ is at most a
fixed constant, since the fixed height test yields
$kX(m)+(v/u)\rho(b-U(m))\le0$ in the limit for this witness.
Here $b=L$ or $H$ respectively. At each fixed crossing ratio
use the lower profile at $L$ at any depth strictly below
$u(h_1(k)-L)$ in proportion to $u$. The transverse margin
forces the height bound and yields (5) of
[the profile proof](THRESHOLD_PROFILES.md#crossings-and-the-lower-rates)
with tilt $\rho v/u$. Send $k$ up to $k_H$ and use
$h_1(k_H)=H$ to get (7). The use of (5) for the crossings
requires no path or bounded ratios elsewhere in the component.

In the remaining case $\rho=1$ and $H<\min_E U+\delta$, use
$$
                 W_H=\max(c,0)+(1+\alpha)/\delta .             \tag{8}
$$
Both inequalities (7) hold for $U(m)\ge\min_E U+2\delta$,
since $k_H\le0$ and $L\le\min_E U$. Elsewhere the right sides
of both inequalities may be increased by
$$
                   D_1=2+2\alpha+|c|                           \tag{9}
$$
for $0<\delta<1$. This follows from $H-U(m)\le\delta$,
$L-U(m)\le0$ and $H-L\le1$. We will pay for this fixed
increase by a cut near that edge of the end. In particular
the cost multiplier in (9) is independent of $\delta$.

## Attachment at the curved boundary

Here the constants can be chosen anew. The record selection will
be made last. Put $r=R/\Delta$, let $s=\gamma R$ for small
fixed $\gamma>0$, and take the old central part
$$
  0\le u,\qquad p_1=\Delta u+q_{H_0}\le R,\qquad
               x-du\le L_1 r,\qquad v\le B_0 r+K u             \tag{10}
$$
with the last constraint only for a vertical ray. Always $u\le r$
in (10), and $-a_* x\le q_{H_0}+u$. Thus the three coordinates
are $O(r)$. For $p_1\ge R$, $u\le s$ use the
[exterior lift](NEGATIVE_TAIL.md#a-curved-boundary-reaching-zero-slope)
to $u'=s$ with $v'=v+c(s-u)$ and the stated formula (6) there
for $x'$. The negative tilt satisfies
$-x\ge(1-\gamma)R/a_*$. If a strictly high inner point exists,
there are no such sources for $\gamma$ sufficiently small:
the fixed pair of this point and a low outer point would have
a strict transverse failure, since the remainder is $o(u+|x|)$.
Otherwise the transverse comparison (7) of that proof applies
for $R\le p_1\le3R$. Its error is $o(R)$ even if $v/u$ is
unbounded, since $s_j=\sigma u\pm vx$ with $v\to0$.
For larger $p_1$ use the $d$ increment. Use the
[exposed end cut](EXPOSED_END.md) with lift size $s$ as in
that proof, so the price is an arbitrarily small fraction of
the disk gain by first taking $\gamma$ sufficiently small.
For sources on $p_1=R$ the lift runs along that level, and
preserves or decreases each limiting transverse depth on $T$.

For $0\le u\le r$, $x-du\ge L_1 r$, use (4) with $C_0=c$.
Take $L_1>|d|+1$ large enough for the end cost, now comparing
to gain proportional to $s$. For the bounded interval $I$
these are all the exterior changes. Use the original radial
joins and the interpolation in $P$ at changed switches as
before. The positive seam here maps to $x'=(d+L_1)r$.

For a vertical ray there is one more change. On $p_1\le R$,
$v\ge B_0r+Ku$ use (4) with $C_0=K$, using the family of
intermediate values on overlaps with the positive tail and
the same taper in $v$ as before. Taper also the exterior
lift for $p_1\ge R$ by this multiplier where $v$ is large.
In that lift use the tapered final level in place of $s$ in
the formula for $x'$. This still preserves the depth comparison.
The changes on the two sides of $p_1=R$ must be joined.
For a source on that rim with $v\ge B_0r+Ku$, join its two
images by a segment. On the exterior side take the original
point if $u\ge s$. The $K$ shift on the central side uses $d$,
hence preserves the transverse comparison, and so does the
exterior image. When a height alternative could be needed the
limiting inner point is at or above the threshold. For $u<s$
the absence of higher contacts and the depth estimate apply.
The segment between the images therefore preserves the required
transverse estimates by first-order interpolation. Its full-row
increments are in the cone of full directions. Its height cost
is included in the large-$v$ end cut. Use segments to original
switches in $P$ where needed. In particular a switch on that
rim has $u=r$ since the low outer and $b_+$ test implies
$x>0$ or $u=x=0$ at all nearby switches.

On the central sloping edge $v=B_0r+Ku$, (4) gives a straight
rim endpoint with $v'=(B_0+K)r$. Indeed
$$
       u(U(o)-L)-a_o x\le R \qquad(a_o=1-Y(o)>0)
$$
throughout (10), and this inequality persists all along the
change by (1) against $L$. Thus $p_1\le R$ throughout, and at
$u'=r$ we have $q_{H_0}=0$. Also $x-du$ is unchanged. The same
checks put the positive seam lift on the straight rim. Include
both endpoints at a common edge, with the joining segment just
described when required. In particular at $p_1=R$ and (3) with
equality both endpoints belong to the ordered boundary. All
the edge images have $u'\ge s$ on (10), and the parts subject
to taper have $v$ sufficiently large to give the disk margin
throughout. Choose $B_0$ large enough also compared with the
fixed size of the $v$ increments. Again all changed sources
tend to $p$. The far points at which the multiplier has reached
zero are completely unchanged.

### Comparisons on attached segments

For the proof of separation and the intermediate value arguments
only, augment each original central component by the segments to
its seam images. For the lift on $p_1=R$ use the curved level
itself, with $v$ increasing at rate $c$ per unit $u$, from the
original level through the final level. These extra curves lie
in (10) and are connected to the actual component. They may
contain $u<s$ and are **not** included in the final replacement.
They satisfy the partial tests on original inner and outer
points against surviving height witnesses to $o(R)$ since
the same increment and end estimates apply to intermediate
positions. For the curved level each intermediate position
has the ordered depths of (7) of the negative-tilt argument.

The following budget makes the comparisons precise.

* In the unbounded case put $D_2>D_1+2(L_1+|d|+1)$ with $D_1$
  as in (9). Cut at depth $D_2r$ on the central part and the
  base form, with a Lipschitz taper equal to one for
  $|\rho U-z_0|\le3\delta$ and zero beyond $4\delta$. Take
  $\delta$ small enough for the volume budget, then choose
  $K>1+|c|+|d|/\delta$ greater than all required $W_H$ of
  (7), (8). The uniform bounds for fixed $\delta$ proved above
  permit this.
* Require the paid height changes on the sloping edge
  to leave a further margin $D_2 r$ at least
  for witnesses in the indicated end neighborhood. This does
  not require increasing $L_1$ after $D_2$ is chosen. On the
  positive seam only the $K$ change can need a large multiplier
  in addition to the ordinary $c$ change, and $q_{H_0}$ is
  identically zero on this seam. In fact the extra margin for
  the curved comparisons is needed **only** at a comparison
  point with $q_H>0$, hence never on the positive seam. For
  the straight comparison involving a left source with $x<du$
  it is also unnecessary on the positive seam. On the sloping
  edge use depth greater than the height cost plus $D_2 r$,
  choosing $B_0$ sufficiently large at the end.
* At $p_1=R$ the exterior lift need pay only its ordinary
  height cost. For a comparison at positive $q_H$ use the
  original endpoint **before** lifting along that level.
  In fact the augmented component can omit this curved
  attachment in the intermediate value argument whenever
  the final endpoint is on the left, since the old $q_H$ is
  then no smaller. If both endpoints were lifted along this
  level, they have the same boundary position. Use the
  original endpoint for quadrant separation as well.
  For the straight single-test argument below a source
  reached from the curved part can always use its original
  transverse depth $R$ at $L$.

Thus whenever a positive $q_H$ calls for extra height slack, a
comparison point can be used either in the original central
component or on the straight sloping-edge lift. In the latter
case use all intermediate height costs as above. Explicitly,
when a moving original inner point fails transversely at the
comparison point by a positive multiple of $R$, it already
failed at the sloping-edge source, up to $o(R)$. This also
works for the strict comparison at a fixed fraction of a depth
of size $o(R)$: the transverse error there must be measured
against that depth. The next paragraph explains how to avoid
requiring such a comparison on a lifted segment.

For $q_H>0$ and a lower comparison at old depth
$t=(H-L)u+q_H$, one has $|x|\le (q_H+u)/a_*$.
If $t/R\to0$ on a lifted segment, the increase in $u$ from
the actual source is at most $u=o(R)$. The same holds for
the change in $v,x$ since $K,d$ are fixed. For a fixed
fraction of $t$ the transverse test at the comparison point
uses $o(u+|x|)$ errors. At the source its **linearized**
transverse excess is no smaller to the needed accuracy:
each outer coefficient against $L$ is nonpositive on the
$d$ increment, the moving inner point tends to $L$ and the
increment is $O(t)$. The source has $u+|x|=O(t)$ as well.
Consequently the actual source had strict transverse failure
even in this case. This proves the height comparison against
the survivor with the same extra margin when needed.

All prescribed costs together can be kept below half the disk
gain by the stated order of choices, since each comes from
[the simultaneous cut](EXPOSED_END.md). In the bounded case
omit the tapered cut, $K$, (8), (9) and the sloping edge.

## The nonextreme contact

Suppose every lower contact except possibly $L$ lacks the
[normal certificate](THRESHOLD_NORMALS.md). Use the displacement
of that proof, supported in the $O(R)$ by $O(R)$ box in the
two coordinates $X,Y-1$, on the joint survivors of the cuts.
The uniform bound from (6) is exactly the profile estimate
needed there. The two zero order changes improve both inner
tests, and all changed poses converge to $p$. The wall and
volume checks in [the extended cut](NEGATIVE_TAIL.md#excluding-the-case-where-only-the-least-lower-contact-can-be-blocked)
apply, with error $O(\tau R)+o_n(R)$ for the original walls
and the unconditional walls at $p$. The actual end is away
from the displacement. Retain original outer witnesses and
surviving height witnesses before displacement for the interval
tests.

Use the record sequence for $L$ of
[the profile proof](THRESHOLD_PROFILES.md#choosing-one-comparison-depth).
Fix the tolerance $\epsilon R$ sufficiently small relative to
the remaining linear volume gain before making that choice.
Take $\tau$ small and the displacement indices increasing
sufficiently slowly along the sequence as in the normal
certificate proof. On the ordered boundary, now used from
$u=s$ onwards on the curved part, trial values of $v$ range
from $cu$ to $Cu$ in the bounded case and from $cu$ to
$B_0r+Ku$ otherwise. The upper and lower endpoints are
continuous. The full test holds to $o(R)$ and the partial
linearized gate fibers are closed intervals. All assigned
endpoints project to these intervals of trial tilts to
$o(R)$ before testing the gates, and the projected endpoint
gates hold to $o(R)$ by the lift estimates. Join required
endpoints by the closed graph over the intervening ordered
boundary as before, using connected endpoint images on overlaps.
If the endpoints have the same position the fiber alone suffices.
Empty fibers at tolerance $\epsilon R$ are necessary, or the
component rule gives a connected competitor of larger volume.

Here are the comparisons for the selected failing triples.
Use their preimages, whose two excesses are at least those
of the images up to $o(R)$. Every lower limit is $L$ by the
displacement. On the curved part the coordinates of limiting
inner points are on $T$. Indeed a strictly high limit requires
the fixed transverse test at the actual left endpoint and in
the full direction $d$, so interpolation at the intermediate
ratio excludes such a failure. If the left endpoint has
$u=0$ or $x/u\to-\infty$, high contacts were already excluded
by the low outer point. At the straight part one may instead
compare to the left endpoint there as in the profile proof.

### Curved comparisons

Take one upper limit $H$ if present, or $H_0$ if both limits
are lower. For two distinct upper limits use the quadrant
comparison below. At the intermediate point $(u',x')$ we have
$q_H>0$. When the upper limit is selected from the failures,
$q_H$ has a positive margin in units of $R$. Thus the original
left endpoint has $x<ku$ for all fixed $k$ sufficiently close
to $k_H$ from below, and lies in $S'\setminus P$.
The crossings for (7) are justified. For $H_0$ without an
upper failure they were supplied by (6).

There is a comparison point $u,v,x$ on the old component or
on its sloping-edge lifts with this same $q_H$, since $q_H$
is nonincreasing on the ordered boundary and zero on the
straight part and at switches. A left endpoint lifted along
the curve has an original $q_H$ no smaller than the target.
Any lifted right endpoint on the curved part would put both
ends at the same position. To reach a right endpoint on the
straight part use the attached sloping-edge segment if needed.
The old positive seam already has $q_H=0$. At the comparison
point $u\le u'$ since $p_1=(H-L)u+q_H\le R$. Use
$$
       x'-x\le k_H(u'-u),\qquad v'=v+W_H(u'-u)                 \tag{11}
$$
with $W_H$ from (7) or (8), projecting $v$ first at cost
$o(R)$ if needed. The first inequality is the
[tilt formula](THRESHOLD_LEVELS.md#the-two-regimes) at fixed
positive excess, valid also for $u=0$. The second preserves
the allowed tilt bounds by $W_H\in I$ and, for the vertical
ray, $W_H\le K$. At $u=0$ an unbounded interval is interpreted
using the cone $v\ge0$ capped by (3).

For the upper test the matching excess forces the old height
inequality against the **same survivor** $m'$, since the
transverse margin is of order $R$. Its increase is at most
$o(R)$ by (11) and the first inequality in (7), unless we
use (8) and the exceptional end strip of (9). In that strip
the increase is at most $D_1r+o(R)$, while the old inequality
has slack $D_2r$. Here $z_0=\min_E U$ and the extra width
in the taper covers convergence of the witnesses.

For the lower test write $t=(H-L)u+q_H$ and $t'=R$.
Use a maximizer in a slowly shrinking neighborhood of $L$
at depth $(1-\lambda)t$, $0<\lambda<1$ fixed. Its height
above one is at least $(\alpha-o(1))(1-\lambda)t$.
The transverse margin is strict by the estimate at the
end of the attachment argument, including at $t=o(R)$.
The old height bound against $m'$ thus gives
$$
 \alpha(1-\lambda)t-Y(m')+xX(m)+v\rho(L-U(m))\le o(R),
$$
with the further $D_2r$ slack in the exceptional strip if
needed. This comparison retains $-Y(m')$ on **both** sides
of the change of pose. Since $t'-t=(H-L)(u'-u)$, (11),
the second inequality in (7) with (9) if needed, and the
record estimate at $R$ give a new height excess at most
$\epsilon R/4+\lambda\alpha t+o(R)$. Let $\lambda$ decrease
to zero. The resulting estimates contradict the weighted
failure even at tolerance $\epsilon R/3$.

For two upper limits use [quadrant separation](LOW_THRESHOLD.md#two-upper-points)
on the augmented component. Both transverse tests have strictly
positive margins at the original left endpoint by the ordered
depths. The right one is unchanged, or is reached by the
sloping-edge comparison segment, or one uses a switch or a
positive seam. Thus the component reaches the other side of
the quadrant. Throughout it the tests hold to $o(R)$ against
the chosen surviving witnesses. The weights cancel the
coefficient of $v$ up to $o(1)$, sufficient since $v=O(r)$.
The moving separation is unchanged. This excludes every
curved failure, including the corner by closedness.

### The straight comparison

For $x/r>d$ use the right endpoint comparison as on the
horizontal cut. Below $d$ the left endpoint on the straight
part may be the corner, now covered at tolerance
$\epsilon R/3$. An upper contact cannot give a transverse
failure since $k_{H_0}\le x/r\le d$. For $L$ we have
$U(m)\ge L$ for every end witness. Use the extreme trial
tilt that minimizes $\rho(L-U(m))v$ for all those witnesses
at once. One failing triple there suffices. Its $\beta>0$
by comparison at the straight left endpoint. All the
single-test separations above work on the original central
component with the following checks.

* When the actual left endpoint was on the curved part, its
  transverse depth at $L$ is $R$, the same as at the corner.
  Thus the preimage of the failure was using the height
  alternative there. For moving separation one needs also
  that the chosen **single outer witness** gives the left
  endpoint on the low side of the height zero graph. This
  follows from the height bound alone and the strict gap
  between the two graphs throughout $0\le u\le r$. It is
  unnecessary for that outer witness to maximize at the
  curved endpoint. A right endpoint from (4) uses the paid
  height comparison as before.
* For the fixed separation, the actual ratio on the curved
  part is below $k_{H_0}\le0$. The selected outer point
  satisfies $A>\xi$ with a strict margin at the intermediate
  ratio $\xi$. Hence at this left endpoint its fixed transverse
  test fails by a positive multiple of $u+|x|$, including
  the case $u=0$. All uses of (5) are therefore justified.
  In the unbounded case with $\ell\le0$ the end-strip argument
  comparing to the actual source uses
  $|x|\le (1+\Delta)r/a_*$ there. For this reason choose
  $L_1>(1+\Delta)/a_*+|d|+1$ at the outset of the curved cut,
  before fixing $D_2$. If $\ell=0$ but $\rho=-1$, either
  extreme tilt has the same effect to $o(R)$, so the upper
  endpoint of the interval may still be used.

The empty fibers are excluded. This proves that a lower
contact strictly above $L$ must have the normal certificate.
The outer face has a point of $Y\ge1$ by restricted overlap
and one of $Y<1$ by (6). There is a positive full direction
$d$, and the selected lower contact has material contacts on
both sides. The [unconditional wall check](FULL_HEIGHTS.md#the-remaining-central-part)
and the two finite gate tests therefore apply, giving the
contradiction. This proves the theorem.

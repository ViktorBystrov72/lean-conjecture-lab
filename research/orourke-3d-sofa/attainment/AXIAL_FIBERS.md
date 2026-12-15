# One-sided approach to an axis with bounded partial tilt

Take a relaxed maximizer and use the selection on its whole marked
component as in [the weak overlap theorem](WEAK_HEIGHTS.md).
Thus the labels have only finitely many components above every
positive diameter and no finite chain of connected label pieces
joins the marks. Write $S_0,S',p,F,P,i,j$ as there. Put
$$
  u=\sigma s_i,\qquad v=-k_i,\qquad x=k_j,
      \qquad \rho=-\sigma\nu_j,\qquad U=\sigma Z+(1-\sigma)/2.
$$
The coordinates $X,Y,Z$ without a subscript refer to row $j$.

**Theorem.** The following assumptions are incompatible.

1. a free low point in row $i$ relative to $S_0$,
2. $u\ge0$ and $|x|\le C u$ locally on $F$ in $S_0$.

We derive the forbidden configuration (1) of the
[wider gate test](WIDE_GATE.md), including its outer witnesses.
For the tilt bound it suffices to have both strict height signs
with the strictly high contacts of row $j$. There is no strict
height overlap assumption on row $i$.

## A direction minimizing the outer support

Every sufficiently near switch has $u=x=0$. Otherwise take a
limit of $x/u$ there and apply the weak overlap theorem. The
[axial direction argument](AXIAL_DIRECTION.md) applies. In
particular $I=[c,\infty)$ for the full row,
$\rho=1$, $E=B\cap\{Y=0\}$ has positive area, and
$$
  t=\min_E U,\qquad T=\{b:(0,1,b)\in B\},\qquad
  L=\min T,\qquad H_0=\min\overline{T\cap(t,1]}                 \tag{1}
$$
are defined, with $L\le t$. Use $b$ for a threshold coordinate
or the corresponding material point. The axial direction
argument gives a number $d_0\in[-C,C]$ satisfying the transverse
inequality on all strictly high pairs and all thresholds $b>t$.

Write $O=\{X=1\}\cap B$, $a_o=1-Y(o)$, and let
$$
 \begin{aligned}
 h(k)&=\max_{o\in O}(U(o)-a_ok),\\
 D&=\{k\in[-C,C]:h(k)\le U(b)+k(Y(b)-1)
                   \text{ on } X(b)=0,\ Y(b)>1,\ b\in B\}.
 \end{aligned}
$$
This is a compact interval containing $d_0$ and all limiting
ratios $k=x/u$ on the nonaxial part of $F$. Minimize the convex
function $h$ there, at $d$. Thus
$$
                   L<h(d)\le H_0.                               \tag{2}
$$
The strict inequality follows from the axial direction theorem.
In particular $H_0>L$. Thresholds strictly below $H_0$ all
satisfy $b\le t$. On $D$, $h$ is nonincreasing up to $d$ and
nondecreasing from $d$.

Here and below, on a bounded region $u,|x|,|v|=O(r)$, use the
linearized tests of [the interval proof](SWITCH_FIBERS.md).
At a limiting threshold $b$ and end witness $m$ the transverse
and height excesses after maximizing the outer point are
$$
   u(h(k)-b)-X(b')+o(r),\qquad
   Y(b')-Y(m')-1+xX(m)+v(b-U(m))+o(r).                          \tag{3}
$$
Primes indicate moving material points. The first expression
with $u=x=0$ is interpreted by homogeneity. Its error is
$o(u)$ on sequences with $u>0$, $|x|\le Cu$, $v=o(1)$, even
if $v/u$ is unbounded. Indeed $s_j=\sigma u\pm vx$, and the
support derivative is uniform on compact sets of ratios by
maximizing over the fixed outer face and taking convergent
subsequences of actual maximizers. Notice that the height
expression retains **both** moving offsets.

## A horizontal cut with one more boundary

In the chart, cut the part of $S'\cap F$ with
$$
                     0\le u\le r,\qquad v\le B_0 r .             \tag{4}
$$
Here $B_0$ will be large. The part shrinks to $p$ since
$v\ge-C'u$ on $F$ and $|x|\le Cu$. Keep the complement of
the relative interior of the cut, using the closed edges
$u=r$ and $v=B_0r$ for attachments. More precisely discard in
$F$ the relatively open region described by both strict upper
bounds, keeping $S'\cap P$ unchanged. On the upper edge
$v=B_0r$ join to $(0,B_0r,0)$ by scaling $u,x$ together to
zero at fixed $v$, then radially to $p$ in $P$. The full
disk margin holds until the radial part, where the disk uses
the low alternative. The full row holds to $o(r)$ by its
cone. Transverse inequalities initially satisfied persist
to $o(r)$ by linearity and the initial width at $p$.
A height change costs at most $(2C+2)r$ in (3), and a fixed
larger multiple of $r$ for all height differences. Pay it by
the [exposed end cut](EXPOSED_END.md) at the upper edge.
All axial switches in (4) use radial segments to $p$ in $P$.

Use the [component rule](SWITCH_BARRIERS.md#replacement-rule)
at $u=r$ with trial tilts $cr\le v\le B_0r$. Project actual
endpoints to this interval at cost $o(r)$. A component
meeting a switch or the upper edge also uses the node
$$
                   (u,v,x)=(r,B_0r,dr)                          \tag{5}
$$
if it has an endpoint at $u=r$. Join (5) to the axis by scaling
$u,x$ to zero at fixed $v$ as above. Components meeting only
switches or the upper edge are already joined through $p$.
The closed incidence proof of the component rule works with
the two edges. On a common edge include both prescriptions.

Here is the check for (5), also for a point
$(r,B_0r,kr)$ with $k\in D$, $h(k)=h(d)$. Use any actual
endpoint of that component on $u=r$ for comparison. For the
new point and the scaling to the axis, any simultaneous
failure of order $r$ must limit to $X(b)=0,Y(b)\ge1$.
A strictly high limit is impossible by $k\in D$. At a
threshold, using (3), it requires $b<h(d)\le H_0$, hence
$b\le t$. The transverse test already failed by order $r$
at the comparison point because its limiting ratio is in $D$
and $h(d)$ is minimal there. The old height test held against
all of $B$, so only a witness limiting to $E$ is relevant.
At the new point the height increase is at most
$$
         2Cr+(b-U(m))(B_0r-v_{\rm old})+o(r).                   \tag{6}
$$
This works with the linearized tests on the new segment too.

For precision the prices may be chosen as follows.

* Cut near the minimum $t$ at depth $D_0r$, $D_0>2C+3$,
  at all sources in (4). Use a Lipschitz taper equal to one
  for $|U-t|\le2\delta$ and zero beyond $3\delta$. Choose
  $\delta>0$ small for the volume budget. This pays (6)
  when $U(m)\le t+\delta$.
* At every source of (4) with $v\ge B_0r/2$ pay a fixed
  multiple of $r$ greater than $D_0r$ and the cost of the
  upper-edge changes. This is possible by the exposed end
  cut with $B_0$ sufficiently large. At the remaining sources,
  if $U(m)>t+\delta$, the second term of (6) pays the first
  when $\delta B_0/2>2C+2$.

This proves the node check. The same comparison works when
$k$ is a limiting ratio and $h(k)=h(d)$. All trial full
tests have error $o(r)$. The disk at $u=r$ has a thickness
bound independent of $B_0$, by the cone estimate of the weak
overlap proof. Use a minimal material subset of the same
volume for the cuts, keeping all original outer and inner
points for the linearized tests and only survivors for the
height witnesses. The cuts are compact and preserve connectedness.
One can keep their total price below half the disk gain.

## The contacts forced by the horizontal cut

A failed interval fiber at tolerance $\eta r$ for some fixed
$\eta>0$ is necessary for every small $r$, as in the interval
proof. Along a sequence of failures let the limiting coordinate
be $\xi=x/r$ between endpoint ratios $\xi_1,\xi_2$.
All three belong to $D$. Every failing point with both excesses
of order $r$ must tend to a threshold by $\xi\in D$ and the
height test. By the check of (6), $h(\xi)>h(d)$. If $\xi>d$,
the right endpoint is actual and $h(\xi_2)\ge h(\xi)$.
Any transverse failure in the limit with a positive margin
in units of $r$ already occurs at that endpoint by (3).
Use its tilt. The height test cannot worsen by order $r$
as $x$ decreases, by $X(m)\ge0$ in (3), a contradiction.
Thus $\xi<d$. Every maximizing $o$ of $h(\xi)$ has $a_o>0$
by $h(\xi)>h(d)$. Transfer all selected transverse failures
to the actual left endpoint by the same outer point.

Use the one or two triples of the interval proof, with common
outer maximizer, and write
$$
       A_l=(U(o)-b_l)/a_o,\quad
       \ell_l=b_l-U(m_l),\quad \beta_l=X(m_l).
$$
The weighted height test gives $\bar\beta>0$ by comparison
with the left endpoint. The coefficients $A_l$ need **not**
be bounded by $d$. The following checks explain how to use
[the two separations](WEAK_HEIGHTS.md#the-two-separations-with-a-vertical-ray)
without that bound.

1. Use $K=0$ in the artificial bound on $v$, which is just
   (4). For a single test the slope of the height zero graph
   is $D'=-c\ell/\beta$ when $\ell>0$, and $D'=0$ otherwise,
   with intercept $-(B+B_0r\min(0,\ell))/\beta$ for the
   actual height offset $B$. For two tests $D'=0$ and the
   height slope in $v$ cancels. If all $A_l\le D'$ the two
   graphs have a gap of order $r$ on the whole band.
   For the other side of the separation use the actual right
   endpoint, a switch or the attachment to the axis at the
   upper edge. In the last case include that segment in the
   old component for the comparison. All its tests hold to
   $o(r)$ against survivors as proved above. At the axis the
   transverse differences are at most one. Thus the same
   graph separation is impossible.
2. For one test with $\ell>0$ and $A>D'$ the fixed separation
   of the weak overlap proof applies. At $x/u\le k$ for
   $D'<k<A$ the fixed transverse failure forces $v=O(u)$
   by that height witness and $|x|\le Cu$. The shrinking
   component therefore cannot escape to the axis, where $v>0$
   away from $p$, without crossing $k$. At the crossing
   $k\beta+c\ell>0$.
3. For one test with $\ell\le0$, $A>0$, use the upper trial
   $v=B_0r$. If $U(m)\le t+\delta$ the strip cut at the
   left endpoint suffices. Otherwise use the
   large-$v$ cut when $v\ge B_0r/2$. Otherwise
   $(-\ell)B_0/2\le2C+1$ is necessary. Choose
   $B_0>2(2C+1)/\delta$. Thus $b>t$. A witness at $t$ has
   strictly positive response, and the two fixed height tests
   exclude every positive $k<A$ with transverse failure as
   in the weak overlap proof. The actual left endpoint is
   below $A/2$ and the required crossing is impossible.
4. For two tests with both $A_l>0$ one has a positive
   response and a zero average response. At the left endpoint
   $x/r\le o(1)$ by the fixed height average. A crossing at
   any $0<k<\min A_l$ is impossible by $k\bar\beta>0$.

Hence two opposite height responses are necessary and
$$
        A_-\le0<A_+,\qquad b_+<U(o)\le b_-,\quad Y(o)<1.
                                                                    \tag{7}
$$
One also has
$$
        b_+\le t<b_-,\qquad
        U(o')\le H_0\quad (o'\in O,\ Y(o')<1).                  \tag{8}
$$
Indeed if $b_+>t$, some end point has $U>b_+$ by the opposite
responses, and another has $U<b_+$. Use the fixed threshold
$b_+$ and low outer point $o$ of (7). From the strictly
negative left ratio a crossing at a small positive $k<A_+$
is necessary because of the positive response. At the crossing
$kX(m)+(b_+-U(m))v/u\le0$ in the limit for every $m\in E$.
The opposite signs force limiting $v/u=0$, impossible by
positive end area. So $b_+\le t$ and $b_->t$. If a low
outer point exceeded $H_0$, choose $b\in T$ with
$t<b<U(o')$. Now $b_+,b$ have strict transverse failures
up to a small positive ratio against $o'$, with opposite
height responses available. Use the same crossing and the
two inequalities against all of $E$ to obtain the same
contradiction. This proves (8).

The actual left endpoint satisfies $x/r\le-\eta'$ and
$h(x/r)\ge H_0+\eta'$ with a fixed $\eta'>0$ for all
sufficiently small levels, choosing an endpoint from a failed
join at each level. Indeed at the intervening coordinate the
margin exceeds $\eta r$ for the contact tending to $b_-\ge H_0$,
and $a_o>0$, $A_-\le0$, $a_o\le1$. Pass to subsequences for
uniformity. The proof of
[the uniform profile estimate](THRESHOLD_PROFILES.md#uniform-bounds-and-the-end-plane)
now applies with $H_0$ in place of $U_O$. Explicitly, there
are $C_1,\epsilon_0>0$ with
$$
       Y(z)-1\le C_1 X(z)
       \quad(X(z)\le\epsilon_0,\ U(z)\le H_0+\epsilon_0).        \tag{9}
$$
Strictly high inner points must have $U\ge H_0+\eta'$
by the fixed transverse test at the negative ratios. For
$X(z)>0$ use a left endpoint with $r=4X(z)/\eta'$ and (3)
against a fixed end point. Any putative unbounded profile
sequence has limiting height one, so the transverse margin
forces the height test and proves the bound.

## The second cut

Assume that (1) of the wider gate test fails at all
$L<b<H_0$ with $b\in T$. This is the only use of the
geometric exclusion. The bracketing and outer witnesses are
available by (7) and the restricted height overlap.

For $H\in T$, $H\ge H_0$, put
$$
 \begin{aligned}
  k_H&=\sup_{o\in O,\ a_o>0}(U(o)-H)/a_o,\\
  q_H&=\max\big(0,\sup_{o\in O,\ a_o>0}
                      ((U(o)-H)u-a_o x)\big).
 \end{aligned}
$$
There is a low outer point by (7). Put $a_*=\max_O a_o$.
By (2), (8), one has $-1/a_*\le k_H\le\min(0,d)$.
For $k\le k_H$ the other outer points have
$U(o)-a_ok\le h(d)\le H$. Thus $h(k_H)=H$, and at
$u>0$, $q_H>0$ one has $q_H=u(h(k)-H)$.
These formulas do not require an upper bound $H$ on the
coordinates of the high outer points. At $u=x=0$ take
$q_H=0$.

Set $\Delta=H_0-L$, $r=R/\Delta$ and replace (4) by
$$
             p_1=\Delta u+q_{H_0}\le R,\qquad v\le B_0r+Ku .    \tag{10}
$$
The constants $B_0,K$ can be chosen anew. On $p_1=R$ the
ordered boundary runs in increasing $k$ with
$u=R/(h(k)-L)$ below $k_{H_0}$ and $u=r$ above it. The
formula below $k_{H_0}$ is strictly increasing in $k$, as
a maximizing outer point has positive $a_o$ there. The levels
of $u$ are at least a fixed positive multiple of $r$ since
$k\in[-C,C]$. Along the boundary $q_H$ is nonincreasing,
with value $(R-(H-L)u)_+$ on the curved portion and zero
on the straight portion. At a boundary point the trial $v$
ranges from $cu$ to $B_0r+Ku$.

On the other edge in (10) join to the axis along that edge by
$$
        (u,v,x)\longmapsto
             (\lambda u,B_0r+K\lambda u,\lambda x),
                     \qquad 0\le\lambda\le1 .                   \tag{11}
$$
Use $P$ from the axis to $p$. As in the first cut, the initial
transverse tests persist to $o(r)$ along (11), and we pay for
the height changes at the actual edge by the exposed end cut,
with $B_0$ chosen after $K$. Add the segments (11) to the
old component for comparison. They stay in (10), take their
$p_1$ and $q_H$ linearly to zero and preserve the estimate
$|x|\le Cu$. The common node for components meeting this edge
or a switch is $(r,(B_0+K)r,dr)$, joined by (11) to the axis.
The node check is given below. No old point on the curved
boundary needs a separate lift.

Use the profile $\alpha=\alpha_L$ of
[the lower rate argument](THRESHOLD_PROFILES.md), finite by (9).
For $H\ge H_0$ used in the comparison with a left endpoint
strictly below $k_H$, take $W_H\ge c$ satisfying
$$
 \begin{aligned}
 k_H X(m)+(H-U(m))W_H&\le0,\\
 k_H X(m)+(L-U(m))W_H&\le-\alpha(H-L) \qquad(m\in E) .           \tag{12}
 \end{aligned}
$$
Here $H$ is an actual threshold. For $H_0$ the left endpoints
of the horizontal cut suffice. For $H\ge t+\delta$ the
[crossing proof](WEAK_HEIGHTS.md#crossings-needed-for-the-curved-boundary)
gives (12). In detail, at each fixed $k<k_H$ near $k_H$ the
test against $H$ fails transversely with positive response to
$v$ at the end point minimizing $U$. The shrinking punctured
component has to cross $k$ to meet the axis, exactly as in
step 2 above. The limiting $v/u$ at these crossings is at
most $|k|/\delta$. At $L$ use the material profile at each
fixed positive fraction below depth $u(h(k)-L)$ and then let
$k$ tend up to $k_H$. This yields (12), with a bound on $W_H$
uniform for fixed $\delta$. If $H<t+\delta$, use instead
$W_H=\max(0,c)+(1+\alpha)/\delta$. The same inequalities hold
for $U(m)\ge t+2\delta$, and elsewhere they hold with
$D_1=2+2\alpha+|c|$ added on both right sides, for
$0<\delta<1$. This follows from $L\le t$, $k_H\le0$
and $H-U(m)\le\delta$.

### Prices and the straight part

All the following choices are independent of $R$.

1. At all sources of (10) and at the base form $Y$, cut to
   depth $D_2r$ near $t$ with a fixed Lipschitz taper equal
   to one within $3\delta$ and zero beyond $4\delta$. Choose
   $D_2>D_1+2C+3+C_1(2+C)$ and then $\delta$ small enough
   for the price. Here $|U(o)-U(b)|\le1$ and $a_o\le1$, so
   $(2+C)r$ bounds every relevant positive transverse depth
   at a limiting threshold for $u\le r$.
2. Take $K$ larger than $0,c$ and all required $W_H$.
   On the edge of (11) pay for all height changes of (11)
   with a further $D_2r$ margin using the exposed end cut.
   Its depth multiplier depends on $K$ but is independent of
   $B_0$. Choose $B_0$ sufficiently large for this price and
   for $B_0\delta>D_2$. The full disk gain coefficient on the
   boundary can be fixed before these choices since the cone
   is $v\ge cu$ and the lower bound on $u/r$ there is fixed.
3. At any straight boundary position with $k_{H_0}\le k\le d$
   occurring between required endpoints, use $v=(B_0+K)r$.
   A strictly high inner limit is excluded by $k\in D$,
   since the endpoints have limiting ratios in $D$.
   Upper contacts have $h(k)\le H_0$ by convexity. Any
   simultaneous failure by order $r$ therefore limits to
   $b<H_0$, $b\le t$, with $X(b')\le(2+C)r$. By (9) its
   old height above one is at most $C_1(2+C)r$. If the
   limiting end witness has $U(m)\le t+2\delta$, the base
   cut pays this term and the $x$ term. Otherwise the
   last term of (3) pays them. This verifies the whole
   indicated portion, including the common node. The same
   check works on its segment (11), since its $v$ is at
   least $B_0r$ and the transverse depth does not increase.
   For $k>d$ use the actual right endpoint as in the
   horizontal proof. When $h(k)=h(d)$ use the large tilt
   check just given.

Take the minimal material and the joint cuts as in the first
comparison. On these survivors use the
[threshold displacement](THRESHOLD_NORMALS.md) at the points
$L<b<H_0$. Use patches avoiding $L$ and $U\ge H_0$ and use (9)
for the uniform upper rate. For any fixed cutoff and finite
field index the support has volume $O(R^2)$ and the two
zero order inner tests improve. All rotation changes here are
$O(R)$ from $p$. The active-wall estimates are
$O(\tau R)+o_n(R)$ with the original supports, since (1) of
the wider test is absent at these contacts. Take the cutoff
exhaustion slowly and $\tau$ small after fixing the tolerance.
In applying the interval test retain original outer witnesses
and surviving height witnesses before displacement. A selected
transverse or height failure of the image implies that of
its preimage up to $o(R)$. The same implication verifies all
new tests in the straight comparison, with the usual separate
wall error. Every selected lower limit on the curved part
must now equal $L$.

### Matching a curved position

Choose the tolerance $\epsilon R$ small compared with the
remaining gain before choosing the [record sequence at $L$](THRESHOLD_PROFILES.md#choosing-one-comparison-depth).
Use the construction with the ordered boundary of (10),
including the projected actual endpoints as in the first cut.
The graph of the linearized inequalities is closed with
interval fibers in $v$ at each boundary position. An empty
fiber is necessary or the connected replacement gives more
than volume $V$ after paying for the common error. The
straight comparison excludes failures there. On the curved
part choose one or two failing triples as before.

For a limiting threshold coordinate $b$ the transverse
excess against its moving preimage at the selected position
$(u',x')$ is
$$
                     R-(b-L)u'-X(b')+o(R).
$$
Thus the same strict transverse failure holds at the actual
left endpoint where the level is no larger. Every selected
inner limit is on the threshold by the height failure and the
test on strictly high contacts in $D$. If two distinct upper
contacts occur, use the
[quadrant argument](LOW_THRESHOLD.md#two-upper-points).
Indeed the maximizing outer witness has $a_o>0$ since the
position is below $k_{H_0}\le d$ and $h(d)\le H_0$. Its $U$
coordinate is at most $H_0$ by (8). The two transverse
coefficients in $u$ are nonpositive, and the average height
cancels the coefficient of $v$. The component augmented by
(11) satisfies the needed tests to $o(R)$ and obeys the band
bound, so it cannot cross the quadrant boundary. Its other
endpoint has at least the intervening level, or the component
reaches the axis as in (11) or at a switch. This is impossible.

Otherwise use the one upper contact $H$ among the failing
limits, or $H_0$ if none occurs. At the intermediate position
$q_H>0$, with a fixed positive margin in units of $R$ when a
failing upper point supplied $H$. In this latter case the left
endpoint is strictly below $k_H$ in the limit, justifying (12).
There is an old comparison point with the same $q_H$, using
(11) when the component reaches the extra edge and using
monotonicity on the ordered boundary at the two endpoints.
By (10) and positivity of $q_H$,
$$
 u\le u',\qquad x'-x\le k_H(u'-u),\qquad
              (H-L)u'+q_H=R .
$$
For the middle inequality use the supremum formula
$x=\sup_{a_o>0}(u(U(o)-H)-q_H)/a_o$. After projecting the old
$v$ to its trial bounds to $o(R)$ take
$v'=v+W_H(u'-u)$. This is within the trial bounds since
$c\le W_H\le K$.

At the upper point the identical $q_H$ gives the old height
inequality against the same survivor. At the lower point use
a profile maximizer at $(1-\lambda)s$, where
$s=(H-L)u+q_H$, $0<\lambda<1$ fixed. Its height above one
is at least $(\alpha-o(1))(1-\lambda)s$. Its transverse test
fails at the comparison point by (3), since the transverse
error is $o(u)$ and $s\ge\Delta u$. When this point is on
(11), the same inequality is strict at the actual source
of that segment. Indeed $k$ is unchanged, the original $u$
is larger and the margin for the maximizer remains at least
$\lambda u_{\rm source}(h(k)-L)+o(u_{\rm source})$.
Thus the height tests hold with the extra cut margin even
if $s/R\to0$. For the selected upper preimage the same
comparison has margin of order $R$. The accompanying change
of height on (11) has already been paid.

Now use (12). For the upper witness the change in height
excess is at most $o(R)$ outside the exceptional strip. For
the lower witness the contribution from $x,v$ decreases by
at least $\alpha(R-s)-o(R)$. Inside the strip the extra cost
in each estimate is at most $D_1r$ and is paid by the cut
of depth $D_2r$. The original moving offset $-Y(m')$ is kept
in both estimates. By the record estimate at $R$ the new
height excess in the lower comparison is at most
$\epsilon R/4+\lambda\alpha s+o(R)$, as in the
[weak overlap proof](WEAK_HEIGHTS.md#curved-comparisons).
Letting $\lambda$ decrease to zero excludes the weighted
failure. The corner is covered by the straight test when it
belongs to a required interval.

The resulting contradiction proves the reduction. The argument
uses only one free low point. It does not provide such a point
at an arbitrary limiting switch.

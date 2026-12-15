# Two lower contacts need oscillating height profiles

Assume the hypotheses of [the component replacement](SWITCH_BARRIERS.md).
Use the selected trace $S'$, the larger trace $S_0$ and the
coordinates $X,Y,U,u,x,k,W,J$ of [the interval proof](SWITCH_FIBERS.md).
Identify a contact $(0,1,b)\in B$ in the coordinates $(X,Y,U)$
with its last coordinate $b$. Call it lower if $b<U_O$ and upper
otherwise. Put
$$
 f_{b,\delta}(s)=
 \max\{Y(z)-1:z\in B,\ X(z)\le s,\ |U(z)-b|\le\delta\},
$$
$$
 \alpha_b=\lim_{\delta\downarrow0}\liminf_{s\downarrow0}
       \frac{f_{b,\delta}(s)}s,\qquad
 \omega_b=\lim_{\delta\downarrow0}\limsup_{s\downarrow0}
       \frac{f_{b,\delta}(s)}s .
$$
Both outer limits exist by monotonicity. The order of the limits
allows nearby contacts on the same line.

**Theorem.** There is a common finite bound on $\omega_b$ for
all lower contacts. At least two distinct lower contacts satisfy
$\omega_b>\alpha_b$. There is also at least one upper contact.

In particular a one-sided obstruction under these hypotheses
cannot have a single well-defined linear growth rate at every
lower contact but one. No geometric regularity of the rest of
the material is used.

## Uniform bounds and the end plane

Write
$$
 h(k)=\max_{o\in O_j}\big(U(o)-a_ok\big),\qquad
 a_o=1-Y(o),\qquad d=\min D_j>0 .
$$
At every sufficiently small $r>0$ there is a point on
$S'\setminus P$ with $u=r$ and
$$
                    h(k)\ge U_O+c                              \tag{1}
$$
for a constant $c>0$. Indeed take the left endpoint in a failed
horizontal join at fixed tolerance $\eta r$ in
[the interval proof](SWITCH_FIBERS.md#at-most-two-triples).
On any sequence tending to zero its subsequence argument gives an
upper contact in the two tests. Even at the intervening coordinate
the limiting support exceeds that upper coordinate by at least
$\eta$, since the offsets $Q_l$ are nonnegative. The same outer
point has $a_o>0$ and the left endpoint ratio is no larger.
This gives (1), for instance with $c=\eta/2$, by contradiction.

Here and below a transverse excess against a moving inner point
$z$ with limit $(0,1,b)$ is, after maximizing the outer point,
$$
                      u(h(k)-b)-X(z)+o(u).                      \tag{2}
$$
This follows from compactness of the body and boundedness of the
ratios, as in [the threshold cut](THRESHOLD_LEVELS.md#the-two-regimes).
For a height test against a moving point tending to $m\in E$,
the corresponding formula is
$$
      Y(z)-1-Y(m')+xX(m)+uW(b-U(m))+o(u),                       \tag{3}
$$
where $m'$ denotes the moving point.

The ratios in (1) can be taken negative, bounded away from zero,
by the same left endpoint argument. Every strictly high inner
point then satisfies $U\ge U_O+c$, by the fixed high test in
the limit. If $X(z)\le cr/4$, $U(z)\le U_O+c/4$ and $Y(z)\ge1$,
all subsequential limits have height one. Thus (2) forces the
height alternative at the pose of (1), and (3) with a fixed end
point gives $Y(z)-1\le Cr$. Setting $r=4s/c$ proves the uniform
profile bound for $0<\delta<c/4$. It also gives
$f_{b,\delta}(0)=0$.

We will use the following fact at every lower contact:
$$
                      U(m)\ge b\qquad(m\in E).                  \tag{4}
$$
At the mixed pair of [the interval proof](SWITCH_FIBERS.md#the-position-of-the-end)
one lower contact $b_+$ has a witness $m_+$ with $U(m_+)>b_+$.
For any other lower $b$ take a sufficiently small fixed positive
$k$ so that $h(k)>\max(b,b_+)$ and $k<d$. The shrinking punctured
components from (1) cross this ratio on their way to switches.
At the crossings (3) applies to both fixed contacts, for every
$m\in E$. Taking a subsequence with limiting ratio $W$ gives
$$
             k X(m)+W(z-U(m))\le0\qquad(z=b,b_+).
$$
The end has positive area, so $W\ne0$. The test at $b_+,m_+$
forces $W>0$, proving (4).

## Crossings and the lower rates

Suppose $k_*$ is the limit of ratios of points on $S'\setminus P$
approaching $p$ and $k_*<d$. For $k_*<k<d$ the punctured
components of those points cross $k$. At any such crossing sequence
with limiting tilt $W$, simultaneously for every lower $b<h(k)$
and every $m\in E$,
$$
        kX(m)+W(b-U(m))\le-\alpha_b(h(k)-b).                    \tag{5}
$$
Indeed for fixed $0<\lambda<h(k)-b$ one can use a material point
with $X\le\lambda u$, $U\to b$ and
$Y-1\ge(\alpha_b-o(1))\lambda u$. To obtain the point take the
maximum defining the profile, sending $\delta$ to zero sufficiently
slowly along the sequence. For each fixed $\delta$ the lower limit
is at least $\alpha_b$. The profile bound makes the height tend to
one, so (2) forces (3) against the fixed $m$. Let
$\lambda\uparrow h(k)-b$. The argument takes place after the tilt
subsequence is fixed and therefore imposes all these inequalities
on the same $W$. By (4) one may always use $\max J$ in (5).
By limits this last assertion extends to $k=k_*$ if $h(k_*)>b$.

For an upper contact $H$ write
$$
 k_H=\sup_{o\in O_j,\ a_o>0}\frac{U(o)-H}{a_o}\le0,\qquad
 q_H=u\max\big(0,\sup_{a_o>0}(U(o)-H-a_ok)\big).
$$
The supremum is over a nonempty set by the interval proof.
If $k_*<k_H$, choose crossings with ratios tending up to $k_H$
strictly from below. At each fixed ratio use (5) before passing
to the next ratio. The fixed upper contact $H$ also uses
the height alternative since $h(k)>H$. Compactness gives
$W_H\in J$ with, for every lower $b$ and every $m\in E$,
$$
 \begin{aligned}
       k_H X(m)+W_H(H-U(m))&\le0,\\
       k_H X(m)+W_H(b-U(m))&\le-(H-b)\alpha_b.                  \tag{6}
 \end{aligned}
$$
Here $h(k_H)=H$ by continuity from the left. Denote the smallest
upper contact by $H_0$, its ratio by $k_0$ and its excess by $q_0$.
The failed horizontal joins supply $k_*<k_0$, since the upper
contact in those failures is at least $H_0$. Thus (6) is always
available for $H_0$.

## Choosing one comparison depth

Suppose at most one lower contact has $\omega_b>\alpha_b$.
Let $L$ be that contact if it exists, and any lower contact
otherwise. Both kinds of contacts exist by the interval proof.
Use the band and boundary of
[the cut at the smallest upper contact](LOW_THRESHOLD.md#the-cut),
$$
           p_1=(H_0-L)u+q_0\le R,\qquad r=R/(H_0-L).
$$
The boundary consists of the curved part $q_0>0$ followed by
$u=r,\ k\ge k_0$. On the boundary segments used for joins,
$u$ is between a fixed positive multiple of $R$ and $r$.
All the graph, incidence, endpoint projection and disk comparisons
of that cut apply with this $L$. They only use $L<H_0$ and the
bounded ratios. In particular, if the joins cannot be made with
error $o(R)$ along any sequence, a fixed $\epsilon>0$ gives
empty fibers at tolerance $\epsilon R$ for all small $R$.

Fix this tolerance and choose a constant $\delta>0$ small enough
that the lower limit of $f_{L,\delta}(s)/s$ is at most
$\alpha_L+\epsilon/8$. Take $R\downarrow0$ on a sequence with
$$
                  f_{L,\delta}(R)\le(\alpha_L+\epsilon/4)R.      \tag{7}
$$
This neighborhood is fixed before taking the material limits of
the failures. It need not isolate $L$. For any other lower $b$
and moving material $z$ tending to its contact, if
$X(z)\le s'=O(R)$ then
$$
                  Y(z)-1\le\alpha_b s'+o(R).                    \tag{8}
$$
For positive $s'$ this follows by using each fixed small
neighborhood of $b$ in the upper limit and then shrinking the
neighborhood, since $\omega_b=\alpha_b$. At $s'=0$ the face
bound suffices.

## The curved part

Use an empty fiber in a required join on the open curved part.
Take one or two triples, a common outer point and convex weights
as in [the two-test argument](SWITCH_FIBERS.md#at-most-two-triples).
The linearized transverse excesses are at least $\epsilon R$,
and the averaged height excess exceeds $\epsilon R$ at every
$W\in J$. The chosen height tests also fail at a common $W$.
At the actual left endpoint the limiting ratio is no larger
than the intervening one. A strictly high inner limit is
impossible by interpolating the fixed high transverse test
between that endpoint and $d$. The fixed high test holds in
either label. The common height failure forces all the inner
limits to be on the threshold and all height witnesses to tend
to the end. In particular (2) applies.

If both limits are upper contacts, the
[quadrant separation](LOW_THRESHOLD.md#two-upper-points)
is unchanged. In that argument each selected upper contact
has transverse depth $R-(H-L)u$, nonincreasing along the curve.
Hence all selected height tests hold at the actual left endpoint.
For a single upper contact the comparison below also applies.

If there is just one distinct upper contact among the tests,
take its coordinate for $H$. Otherwise, with only lower contacts,
take $H=H_0$. Write $u',x'$ for the intervening point.
In the first case $q_H\ge\epsilon R-o(R)$, so the left endpoint
is in $S'\setminus P$ with limiting ratio strictly below $k_H$.
In the second case (6) is available independently. In both cases
$q_H>0$ and there is an old point of the band component with the
same $q_H$. Indeed $q_H$ is continuous, nonincreasing on the
ordered boundary, and zero at a switch. The old coordinates
$u,x,W$ obey
$$
       0<u\le u',\qquad x'-x\le k_H(u'-u),\qquad
       u'W'=u W+(u'-u)W_H                                     \tag{9}
$$
where the last equation defines the trial tilt $W'\in J$ after
projecting $W$ to $J$. The first two inequalities follow from
$p_1=(H-L)u+q_H$ at positive $q_H$ and the
[tilt formula](THRESHOLD_LEVELS.md#the-two-regimes).
An upper test is protected by the first line of (6), since the
transverse excess of its moving inner point has not changed
to first order.

For each selected lower limit $b$ put
$$
      s=(H-b)u+q_H,\qquad
      s'=(H-b)u'+q_H=R-(b-L)u'.
$$
Both are positive. The moving inner point has $X(z)\le s'$ by
the strict excess. By (7) if $b=L$ and (8) otherwise,
$$
                   Y(z)-1\le\alpha_b s'+\epsilon R/4+o(R).
$$
At the old point, for fixed $0<\lambda<1$, use a maximizer in a
slowly shrinking neighborhood of $b$ at depth $(1-\lambda)s$.
As in (5) it has height above one at least
$(\alpha_b-o(1))(1-\lambda)s$. Even if $u=o(R)$ the transverse
excess is strictly positive since $s\ge(H-b)u$ and its error is
$o(u)$. Thus
$$
            \alpha_b(1-\lambda)s+xX(m)+uW(b-U(m))\le o(R)
$$
for the fixed limiting end point. Use (9), the second line of (6)
and $s'-s=(H-b)(u'-u)$ in (3). The new height excess is at most
$$
                  \epsilon R/4+\lambda\alpha_b s+o(R).
$$
Since $s=O(R)$, letting $\lambda$ decrease to zero contradicts
the averaged failure. This reasoning needs no order between $b$
and $L$. The corner reached from an open curved segment is covered
by taking limits in the closed fiber graph.

## The straight part

As in [the proof for one lower point](THRESHOLD_LEVELS.md#the-straight-part-of-the-cut),
an empty fiber can occur only with limiting ratio $\xi<d$.
The right endpoint argument for $\xi>d$ uses an actual endpoint.
The left endpoint on the straight part can be a corner already
covered from the curved side, with error at most
$\epsilon R/3+o(R)$ there by the preceding estimates if the
tolerance in the curved argument is decreased to $\epsilon R/3$
and (7) is kept as stated. More explicitly, an empty fiber
on the open curved part even at this smaller tolerance is
impossible on a subsequence, since the strict transverse margins
remain fixed and the final height bound there is $\epsilon R/4+o(R)$
in upper limit. A corner that is itself an actual endpoint uses
the original tests.

Every triple whose transverse excess at $\xi$ is at least
$\epsilon R$ also fails transversely at the straight left endpoint
by comparison with $d$. Thus if it fails in height by at least
$\epsilon R$ at $\max J$, its limiting inner point is on the
threshold and the end witness is on $E$. The outer limit $o$
has $a_o>0$. No upper contact is possible on $[k_0,d]$, by
interpolation. By (4) it suffices to treat this one test at
$\max J$, which is where its limiting height response is smallest.
In fact the empty fiber must fail at that very tilt.

Let $b$ be the lower limit and let the actual starting point
of the join have limiting ratio $k_*\le\xi$. It is in
$S'\setminus P$ for small $R$ since $\xi<d$.
If $b\ne L$, the moving inner point satisfies
$X(z)\le r(h(\xi)-b)$ with a fixed positive margin in units
of $r$, by (2). Use (8) with this depth and (5) with $\max J$,
including its endpoint extension. They give height excess
at most $o(R)$, impossible.

If $b=L$, use the single-test proof in
[the straight part argument](THRESHOLD_LEVELS.md#the-straight-part-of-the-cut).
In detail the coefficient $\beta=X(m)$ is positive, since
at the straight left endpoint the height holds to
$\epsilon R/3+o(R)$ and replacing its tilt by $\max J$ cannot
increase the height to first order. Take
$A=(U(o)-L)/a_o$ and $D=-(L-U(m))\max J/\beta$. If $A>D$,
the fixed test excludes a ratio between $D$ and $A$ on the
punctured component of the actual starting point. If $A\le D$,
the moving test separates the band component. For an actual
curved starting point the latter uses $X(z)\le R-\epsilon R+o(R)$
at the corner and unchanged transverse depth $R$ there and
at the actual start. In both cases the contradiction is the
same as for one lower contact.

The putative empty fibers have all been excluded on the selected
sequence. The [volume comparison](SWITCH_BARRIERS.md#volume-comparison)
then contradicts maximality. This proves the theorem.

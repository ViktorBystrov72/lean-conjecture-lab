# The lower side of the threshold needs two contacts

Use the assumptions and notation of
[the interval argument](SWITCH_FIBERS.md), in particular the
signed transverse coordinate $U$ and $U_O=\max_{O_j} U$.

**Theorem.** There are at least two distinct points of
$T=\{X=0,Y=1\}\cap B$ with $U<U_O$. There is also at least one
point of $T$ with $U\ge U_O$. The conclusion about the two lower
points holds regardless of the cardinality of the upper set.

The second assertion is already in [the two-test theorem](SWITCH_FIBERS.md).
For the first, the [cut at a threshold](THRESHOLD_LEVELS.md)
can use a different comparison point for each obstructing pair.
This note proves that extension. Here lower and upper on the
threshold refer to $U$, with $Y=1$ fixed.

## The cut

Suppose there is just one lower point $b_L$, with $U(b_L)=L$.
Put $H_0=\min\{U(b):b\in T,\ U(b)\ge U_O\}$. Use the cut
$p_1\le R$ of [the two regimes](THRESHOLD_LEVELS.md#the-two-regimes)
with $H=H_0$. Thus $r=R/(H_0-L)$ and
$$
 p_1=(H_0-L)u+q_0,\qquad
 q_0=u\max(0,\sup_{a_o>0}(U(o)-H_0-a_ok)),
 \qquad a_o=1-Y(o).
$$
At $p$ use zero for these quantities. The ordered boundary starts
with a curved part of increasing $u,k$ ending at
$u=r,\ k=k_0=\sup_{a_o>0}(U(o)-H_0)/a_o\le0$. The rest has $u=r$
and increasing $k$. For any required join all its intermediate
points satisfy $cR\le u\le r$ for a fixed $c>0$.

The profile $f(s)$ of [the lower point](THRESHOLD_LEVELS.md#a-material-profile-at-the-lower-point)
is taken using $U\le(L+H_0)/2$. The proof that maximizers tend
to $b_L$ is unchanged. In fact the earlier interval obstruction
supplies a strict transverse violation in the limit against a point
with $U\ge H_0$, so every strictly high inner contact has $U>H_0$.
The argument there with $H_0$ gives $\alpha<\infty$ and a sequence
$R\to0$ satisfying
$$
      f(R)\le f(s)+\alpha(R-s)+o(R)\qquad(0\le s\le R).          \tag{1}
$$
Use the same sequence throughout.

## Comparing at an arbitrary upper point

For $H=U(b)\ge H_0$, $b\in T$, define
$$
 k_H=\sup_{a_o>0}(U(o)-H)/a_o,\qquad
 q_H=u\max(0,\sup_{a_o>0}(U(o)-H-a_ok)).
$$
In particular $k_H\le k_0$. The function $q_H$ along the
ordered boundary is $\max(0,R-(H-L)u)$ on the curved part,
then zero on the straight part. It is zero at all sufficiently
near switches. Wherever $q_H>0$ in the band, $k<k_H$ and
$p_1=(H-L)u+q_H$.

Suppose actual points of $S'\setminus P$ have limiting ratios
strictly below $k_H$ on a sequence approaching $p$. Their punctured
$F$-components go to switches. By exactly the crossing argument
in [the profile estimate](THRESHOLD_LEVELS.md#a-material-profile-at-the-lower-point)
there is a $W_H\in J$ with
$$
 \begin{aligned}
 k_H X(m)+W_H(H-U(m))&\le0,\\
 k_H X(m)+W_H(L-U(m))&\le-(H-L)\alpha\qquad(m\in E).             \tag{2}
 \end{aligned}
$$
In that argument the comparison points have $k\uparrow k_H$
from below, hence $q_H>0$ and $p_1\ge(H-L)u$. This justifies
using the same profile and its lower limit for every such $H$.

Consider an intervening point on the curved part of a required
join, with $q_H>0$. For a prescribed finite list of triples whose
inner points tend to $b_L$ or $b$, assume their transverse excesses
are each at least $\epsilon R$ there. Suppose (2) holds. A single
$W'\in J$ makes all their height excesses at most $o(R)$.
Here and below the assertions concern sequences of such joins
as $R\to0$.

Indeed, by monotonicity on the boundary and continuity in the
old component, there is an old point of the component with the
same $q_H$. In a join to the full direction use a switch of the
component as the other old endpoint. If $u'$ is the target level
and $u$ the old level then $u\le u'$ and
$$
 x'-x\le k_H(u'-u),\qquad (H-L)(u'-u)=R-p_1 .
$$
The first inequality follows from the supremum formula at fixed
$q_H>0$. Use $u'W'=u W+(u'-u)W_H$ after projecting the old ratio
to $J$. The [two height comparisons](THRESHOLD_LEVELS.md#the-curved-part-of-the-cut)
apply verbatim with $q_H,H,k_H,W_H$. For $b$ the unchanged
$q_H$ forces the same old height test. For $b_L$ the change in
$f$ is bounded by (1), and the second line of (2) pays for its
linear part. It is enough to check witnesses tending to $E$,
as all others have strict height slack. This proves the assertion.

## A failure on the curved part

Use the compact graph of permitted tilt ratios over each proposed
join. As in [the interval argument](SWITCH_FIBERS.md#at-most-two-triples),
failure at tolerance $\epsilon R$ gives one or two triples with
linearized transverse excess at least $\epsilon R$ and with a convex
average of linearized height excesses greater than $\epsilon R$
**for every** $W\in J$. Take a common maximizing outer witness.
On the curved part $k\le k_0<d$, where $d\in D_j$. The first
endpoint is an actual point with $k_{\rm left}\le k$. Take
subsequences for all ratios, material points and convex weights.

Each limiting inner point is on the threshold. A point strictly
below has a strict height alternative, whereas for one strictly
above, the limiting transverse inequality holds at both
$k_{\rm left}$ and $d$, hence at the intervening ratio. For
the height conclusion use that the selected height tests fail
at a common tilt by a fixed multiple of $R$. The limiting height
witnesses therefore lie on the end. For every selected inner
limit of coordinate $U_b$ the worst transverse excess at this
intervening point is
$$
                  R-(U_b-L)u-X(b')+o(R),                        \tag{3}
$$
where $b'$ is the moving inner point. At the left endpoint
the level is no larger and $U_b\ge L$. Thus all these inner
points already use the height test at that endpoint, and the
endpoint is in $S'\setminus P$.

If the selected limits include at most one distinct upper point,
take $H$ from that point. Then (3) implies $q_H\ge\epsilon R-o(R)$,
so the limiting ratio at the left endpoint is strictly below
$k_H$. The preceding comparison contradicts the averaged height
failure. If there is no upper point, use $H_0$ and (2) known for
$H_0$ from the original interval obstruction. At the corner
$q_0=0$ take the limit of the curved joins, or apply the straight
part argument below to a join starting at an actual corner point.

## Two upper points

The remaining failure on the curved part has two upper points.
The two height tests can be taken with opposite slopes in $W$
and weights cancelling that slope, since otherwise one test
would suffice by the [interval alternative](SwitchBarriers.lean).
Their limiting transverse coefficients have
$$
    a=1-Y(o)>0,\qquad U(o)-U_b\le0 .
$$
The first follows from a fixed positive transverse margin divided
by $R$ and $k\le0$. Call the intervening level and tilt $u_*,x_*$.
In the entire old component at $u\le u_*$ the linearized
transverse excesses of the same two moving triples are
$$
           -Q_l+(U(o)-U_{b_l})u-a x+o(R)
           \qquad(Q_l=1-X(o')+X(b'_l)).
$$
They therefore both exceed $\epsilon R/2$ for $x\le x_*+\delta R$
and small fixed $\delta>0$. The average height excess is
$\bar B+\bar\beta x+o(R)$, with
$\bar B$ the average of the original offsets and limiting
$\bar\beta\ge0$. Here one may keep the original weights in
$\bar B$. Cancellation of the $W$ coefficient is exact before
taking limits. Consequently the average is positive for
$x\ge x_*-\delta R$, decreasing $\delta$ if needed.

At the actual left endpoint all the selected height tests hold,
so $x<x_*-\delta R$. At every old point on $u=u_*$ the band
condition gives $x\ge x_*$ by the strict decrease of the positive
part of $g$ in the cut formula. Here $q_0>0$ by (3).
No point with $u\le u_*$ and $x=x_*$ is possible. Thus the
component cannot leave $\{u<u_*,\ x<x_*\}$, since it avoids the
boundary of this open set. But the other actual boundary point
has $u\ge u_*$, or else the component must contain a switch, which
cannot satisfy both transverse failures. This is a contradiction.

## The straight part and the volume

For $k\in[k_0,d]$ on the straight part no upper threshold point
can give a positive transverse excess of first order. At $k_0$
this follows from $U_b\ge H_0$ and the definition of $k_0$, and
at $d$ from full feasibility. Use linear interpolation. The
[straight part proof](THRESHOLD_LEVELS.md#the-straight-part-of-the-cut)
therefore applies unchanged, with $H_0$ in the cut formula.
In particular the only limiting inner point in its separating
tests is $b_L$. The corner can be included by the closed fiber
graph after checking the open curved part.

All the joins thus have uniform error $o(R)$ on the chosen
sequence. The compact incidence and free disk arguments in
[the cut proof](THRESHOLD_LEVELS.md) give a competitor of volume
greater than $V$, as required for the contradiction.

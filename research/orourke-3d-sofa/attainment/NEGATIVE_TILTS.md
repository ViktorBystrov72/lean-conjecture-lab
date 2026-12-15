# An area bound for negative tilts alone suffices

Here is a variant of the [two-scale exclusion](NO_ISOLATED_PAIR.md).
It requires a strong area estimate only at negative $d_1$.
There is no regularity assumption on the speed at which the graph
ceases to be flat.

Assume hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md).
Near the first free singleton put
$$
 q=q_1,\quad l=Y_1-Y_{01},\qquad
 X_1=1-f(q,l),\qquad f(q,l)=\max_R(tq+d l-A),                    \tag{1}
$$
with $d=d_1$, $A=A_1$. Use a small fixed free box. We recall
three facts from [the graph argument](NO_ISOLATED_PAIR.md#the-local-graph)
and [the contact distribution](OSCILLATING_SUPPORT.md#why-extremal-packets-can-be-used-here).

* $A\ge0$, $|d|\le C t^2$, and $A=\Phi_1(t)+o(t^2)$.
  All active planes tend uniformly to the switch as the base
  point tends to zero.
* At every graph point near the origin at least one active
  plane has a transverse inner endpoint. The compact endpoint
  support gives this statement even if the branch has zero
  weight in the limiting packet. The slopes $(t,d)$ of all
  active planes agree at differentiability points.
* For such a plane with $t\ne0$, if $A/t^2$ is sufficiently
  small then $|d|\ge c_0t^2$ for a fixed $c_0>0$. This follows
  from $F_1-A+d(Y_b-Y_{01})\le\Psi_1(t)=o(t^2)$.

**Area hypothesis.** Fix $\beta=1/4$. Suppose for each sign
$\epsilon$ and any $0<a<b<B_0$ we have the following estimate.
If $T\downarrow0$, $r/T\to0$, $r>0$ and
$$
     \Phi_1(\epsilon s)\le\beta\gamma_1 s^2
                              \qquad (r\le s\le B_0T),           \tag{2}
$$
the area in the $(q,l)$ plane of differentiability points with
$aT\le\epsilon t\le bT$ and $d\le-c_0t^2$ is at most $CTr^2$.
The same $c_0$ as above or a smaller one can be used.

**Claim.** This hypothesis is impossible.

## A bound on the last crossing

Consider any sequence of planes with $T=|t|\to0$, $d<0$,
$A\le C_1 L T^2$ where $L\downarrow0$ and $C_1$ is fixed.
Take the sign $\epsilon$ of $t$. Let $r$ be the last crossing
$\Phi_1(\epsilon r)=\beta\gamma_1 r^2$ below $T$.
It exists for small $T$ by the
[upper limit on each side](OSCILLATING_SUPPORT.md#reaching-the-upper-coefficient),
since $\Phi_1(t)=o(T^2)$. Monotonicity gives $r/T\to0$.
We claim
$$
                              r\le C L T .                      \tag{3}
$$
Otherwise take a subsequence with $r/(LT)\to\infty$, so
$A=o(Tr)$. The [forced patch construction](NO_ISOLATED_PAIR.md#a-forced-patch-of-surface)
applies starting at (4) there, with $\epsilon q$ as its horizontal
coordinate. Its witness has $d l_*<0$, hence $l_*>0$.
In the patch every active plane has **negative** tilt by the
sign of $l$ and comparison with the interpolated witness.
Its intercept divided by squared slope tends uniformly to zero.
Thus at differentiability points its tilt is at most $-c_0t^2$,
and the patch has area at least $c r^2/T$ at slopes in
$[T/2,C_2T]$ in the signed coordinate. Extend the gap slightly
beyond the essential supremum of these slopes as in
[the closing argument](NO_ISOLATED_PAIR.md#closing-the-estimate).
This uses only the quadratic slope bound for the support and
the vanishing intercept ratios. Applying the area hypothesis
gives $c r^2/T\le CTr^2$, impossible. This proves (3).

## A strip below the singleton

For small $l>0$ let
$$
              m(l)=f(0,-l),\qquad p(l)=\sqrt{m'_+(l)} .
$$
By uniqueness of the singleton and local filling,
$m(l)>0=m(0)$. Convexity, the vanishing active slopes at zero
and (1) imply that $p$ is positive, nondecreasing, tends to
zero and $m(l)\le l p(l)^2$. For almost every $l$ take a
realizing plane at $(0,-l)$ with an inner endpoint. Then
$-d=m'(l)>0$, $A\le C l t^2$ and
$c p(l)\le |t|\le C p(l)$. Hence on at least one of the two
horizontal half intervals $|q|\le\eta l p(l)$,
$$
                f(q,-l)\ge m(l)+c p(l)|q| ,                     \tag{4}
$$
using the sign of this realizing slope. Fix a sufficiently small
$\eta>0$. We may count the measurable set satisfying (4) on
both halves, ignoring a null set of heights and nondifferentiable
points of the graph.

At each counted differentiability point use $(t,d,A)$ for an
active plane with an inner endpoint. We first have
$|q|\le C l |t|$. Indeed
$c p(l)|q|\le |t|\,|q|+C l t^2$. If $|t|\ge c p(l)/2$
use the width of the strip. Otherwise use this last inequality
and divide by $c p(l)/2$. It follows that $t\ne0$ and
$A\le C_1 l t^2$ by positivity of $f$. Therefore
$|d|\ge c_0t^2$. If $d>0$ we would have
$$
             f(q,-l)\le |t|\,|q|-c_0 l t^2\le q^2/(4c_0 l),
$$
contrary to (4) for small fixed $\eta$. All counted points
thus have $d\le-c_0t^2$.

## No abrupt increase can evade the area test

For small $L>0$ put $P=p(L)$ and $\lambda=\sqrt P$.
Consider the strip above for $0<l<(1-\lambda)L$.
Testing its active plane also at $(0,-L)$ gives
$$
         c_0\lambda L t^2\le m(L)+|t|\,|q|
                              \le LP^2+\eta LP|t|.
$$
Thus $|t|\le C P/\lambda$. For these points (3) applies with
the same upper parameter $L$.

Split the slopes by sign and into dyadic intervals $[T/2,T]$
up to this bound. On each nonempty part the counted area is
at most $C L^2 T^3$. Here are details that avoid assuming the
gap extends beyond the top of a dyadic interval. Let $s_*$ be
the supremum of the absolute slopes in the part. The corresponding
support ratio $\Phi_1(\epsilon s_*)/s_*^2$ tends uniformly to zero
as $L\to0$, by $A\le C_1Lt^2$, the uniform intercept estimate
and continuity. By (3), for slopes approaching $s_*$ the last
crossing was at most $C L s_*$. Thus (2) holds from $C L s_*$
to $s_*$ and a fixed fraction beyond by the derivative bound
on $\Phi_1$. Use the area hypothesis with scale $s_*$,
$a=1/2$, $b=1$ and this slightly larger upper endpoint.
All constants are uniform, as a contrary sequence of nonempty
parts would satisfy exactly the same hypotheses.

Summing the cubes of the dyadic scales and allowing the final
height interval of length $\lambda L$ now gives
$$
   0<F(L):=\int_0^L l p(l)\,dl
          \le C L^2\big((P/\lambda)^3+\lambda P\big)
          \le C' L^2 p(L)^{3/2}.                                \tag{5}
$$
We used the strip width in (4) for the lower bound on counted
area. At almost every $L$ we have $F'(L)=L p(L)$, so (5)
implies
$$
                (F^{1/3})'(L)\ge c L^{-1/3}.
$$
Integrate first from a positive lower endpoint, then let it
tend to zero. It follows that $F(L)\ge c' L^2$, contradicting
$F(L)\le L^2p(L)/2=o(L^2)$. This proves the claim. In particular
the argument permits arbitrarily fast decay of $m(l)$ initially.

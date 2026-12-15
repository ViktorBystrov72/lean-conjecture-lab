# Pressure concentrated near the other threshold

This is a second test on the negative tilts in a
[gap](GAP_AREA.md). It uses **no** inward direction at either
threshold. A packet charged on the first free outer graph has to
pay for it on the second free outer graph. Probes at three slopes
bound this second area, unless some of the second transverse
contacts are very close to the height threshold as well.

Use hypotheses 1 and 2 of the gap estimate, and assume
$\kappa_1\kappa_2\ne0$. We use [signed cuts](SIGNED_CUTS.md)
for the bound on the opposite support. Take the notation
$k,u,G,\Lambda_\sigma$ of [the threshold test](THRESHOLD_APPROACH.md).
Fix the sign $\sigma$ and suppose $\Lambda_\sigma\ne0$.
Fix $0<a<b<B_0$, $c_0>0$. Write
$$
 R=rT,\qquad
 \Phi_1(\sigma s)\le\gamma_1s^2/4\quad (r\le s\le B_0 T),
 \qquad r/T\longrightarrow0,\qquad T\longrightarrow0 .
$$
Consider the band
$$
             aT\le \sigma t\le bT,\qquad d_1\le-c_0t^2.          \tag{1}
$$
The angle parameters are $t,v,d_1,d_2$ as in the gap estimate.

## Result

Retain the upper label $D$ alone in an open neighborhood of (1)
on the trace, as justified below. Use any
[common probability on packets](FORCES.md) for these closed
labels. Write $X,Z,U$ for the transverse pairs of rows one and
two and the upper height pairs, respectively, with masses
$t_X,t_Z,t_U$ in the packet. These masses include the weights.
The outer normal of a pair points from the inner point towards
the outer support, with normal component of the difference one.
The second transverse pair is oriented with the outer point
on the side $X_2=1$. The height pair uses the top as outer point.

There are constants $C,K,\delta_0>0$ independent of the gaps,
for all sufficiently late gaps, with the following properties.

* In each packet on (1) with $t_X>0$ both $t_U,t_Z$ are
  positive and $t_X\le C t_U$. The quantity $|d_2|+\Delta_2$
  is at most $C R$.
* Let $m$ be the weight of the $Z$ pairs whose inner point
  $b'$ has current height difference from the top at most
  $1+K(R+T^4)$. This difference is at least one by activity.
  Then, for the packet law $\mu$,
  $$
     \int_{\text{(1)},\ t_X>0,\ m\le\delta_0 t_U}
                         t_X\,d\mu \ \le\ C T R^2.             \tag{2}
  $$
  If every maximizer of $\sigma G$ on the top has $x\ne u$,
  one may use $1+KR$ instead.
* In all the other packets with $t_X>0$ there is a positive
  weight on a $Z$ inner point in this narrow height range.
  In fact $m\ge c t_X$. Every such point, as well as every
  inner $U$ endpoint, satisfies
  $$
             0\le X_2\le C R,\qquad |q_2|\le Cr,\qquad
          Y_2=1-|v|\Lambda_\sigma+o(T).                        \tag{3}
  $$
  In particular both kinds of endpoints approach along the
  same signed line of [the threshold test](THRESHOLD_APPROACH.md).

Because $TR^2=T^3r^2$, (2) is smaller than the required
$Tr^2$ in the [negative tilt test](NEGATIVE_TILTS.md).
If both signs have nonzero $\Lambda_\sigma$, there must be
gaps and a sign on which the integral of $t_X$ on the
exceptional packets divided by $Tr^2$ is unbounded. This is a
statement about a positive amount of pressure at each of those
scales. It does not imply a positive limiting weight at the
switch.

## Coordinates and labels

Fix a slightly larger band of positive absolute slopes, still
with room in the assumed gap. Work in a small rotation chart at
the switch. On a relative neighborhood of (1) every pose of the
lower label has the first row full. Indeed any inner failure
would be at $Y_1\le1+O(T)$, where the negative tilt and the
gap give $P_1(Y_1)\ge\Delta_1\ge cT^2$, contrary to
$\Psi_1(t)=o(t^2)$. The second row is already full at a lower
pose. Thus we can erase the lower label on this relative open
set without changing the trace or either mark. Shrink the set
so it does not meet the switch. The remaining closed labels
suffice for the packet argument, which only uses the closed
cover of the marked connected source. This is important because
a full second row could otherwise apply pressure through an
inner point strictly **below** threshold.

Use independent parameters
$$
       x=\sigma\operatorname{sign}(\Lambda_\sigma)v,\qquad
       d=d_1,\qquad e=d_2,\qquad q=(x,e).
$$
Here $x$ denotes a signed angular coordinate and $x_m$ still
denotes a material abscissa. The change of coordinates is smooth
and nonsingular since
$$
        a_2=e-\kappa_2 v,\quad c=(d-\kappa_1 v)/(1-\kappa_1 a_2),
                 \qquad t=v-a_2 c .
$$
Thus $a_2$ here is the third-row coefficient denoted by $a$
in the gap estimate. The second row is independent of $d$.
The $x$ coordinate varies over an interval containing (1) with
room of order $T$, by the interval property of the original
trace and $v=t+O(t^2)$. The probes below may use **either**
label remaining at a pose, and need not satisfy (1).

## Rates and the opposite margin

Use the gradients of the unit differences in these parameters.
The weighted sum of the gradients is zero by the packet torque
equation, since every tangent velocity is a rotation velocity.
Uniformly for packets as in the first assertion the following
estimates hold, in coordinate order $(x,d,e)$.

1. Each $X$ gradient is $(o(1),-h_X,o(1))$ with $h_X\ge c>0$.
   For an active pair the inequality
   $\Delta_1+d(Y_1(b')-Y_{01})\le\Psi_1(t)$ forces
   $Y_1(b')\ge Y_{01}+c$. The outer points converge to
   the first singleton. Differentiation in $d$ therefore gives
   the asserted sign, and variation of the centered first
   slope has limiting rate zero by the first contact line.
2. Each $Z$ gradient is $(o(1),0,O(1))$. Its $e$ component
   is $Y_{02}-Y_2(b')+o(1)$. This follows from the second
   contact line and convergence of its outer points.
3. Each $U$ gradient has the form
   $$
      (|\Lambda_\sigma|+o(1),\ u-x_m+o(1),\ 1-z_m+o(1))
   $$
   with $m$ now the top witness in the pair. Indeed the
   height row at the origin has derivatives
   $\sigma\operatorname{sign}(\Lambda_\sigma)\nabla G,-e_x,-e_z$
   in the three parameters, and the limiting gate point is
   $k$. All limiting top witnesses maximize $\sigma G$
   [on the top](END_CORRECTION.md#selecting-the-ends).

The $d$ equation gives $0<t_X\le C t_U$ and at least one $U$
pair with strictly positive $d$ derivative. Then the $x$
equation gives $0<t_U=o(1)t_Z$. The $e$ equation now yields
a $Z$ pair with $Y_2(b')\ge Y_{02}-o(1)$.
At this point and at the $U$ inner point the bound
$$
        \Delta_2+e(Y_2(b')-Y_{02})\le\Psi_2(v)\le C R
$$
holds by the signed cuts. Use the first of these points for
$e\ge0$, the second for $e<0$. Since $\Delta_2\ge c_*|e|$
and $Y_{02}>1$, this proves $|e|+\Delta_2\le CR$.

At all $Z,U$ inner points $-X_2-vq_2\ge-CR$. Combine
this with $X_2\ge0$ and the opposite support bound at
$(1+\eta)v$ for a small fixed $\eta>0$ to get the first
two estimates in (3). For points in the stated height range,
$Y_2=1+O(T)$, so they approach $k$. The expansion of the
height row on the trace and the selection of its maximum then
give the last estimate in (3), since $R+T^4=o(T)$.

## Available comparison poses

Write
$$
 W_2(v)=\sqrt{1+(1+\kappa_2^2)v^2}-1-\Phi_2(v).
$$
At every pose under study $W_2(v)\le C R$ by
[the margin comparison](SMALL_MARGIN.md#the-two-profiles).
Its Lipschitz constant over enlarged bands is $O(T)$ by
convexity of $\Phi_2$ and its quadratic bound. On the trace
$|e'|\le C W_2(v')$ at every neighboring pose. Thus for each
fixed $L>0$ and sufficiently late gaps, all trace poses with
$|x'-x|\le L R$ have $|e'|\le C_1 R$, with $C_1$ independent
of $L$. Always restrict these comparisons to the same local
patch. In particular all the probes used below exist with
$\|q'-q\|=O_L(R)$.

We show that the transverse inequality for every $Z$ pair
of the packet **outside** the narrow height range still holds
at all these probes. We will fix $L$ before choosing $K$.
For $Y_2(b')$ separated above one the assertion is immediate.
In general use the old $U$ top witness with positive $d$
derivative, and its inner point $b_U$. The height at $b'$ is
measured using this same witness, also a true extremizer for
$b'$. If its old height difference is $1+\rho$, then
$$
                    |b'-b_U|\le C(\rho+r).
$$
Indeed the two points have $X_2=O(R)$ and $q_2=O(r)$,
and the height functional has derivative tending to one in
absolute value along $(0,1,\kappa_2)$ in the second chart.

First $d'-d\ge -C_L R$. To see this use an old $X$ pair.
At every probe the inner point remains strictly high in row
one, and its transverse difference with the old outer witness
is at most one. The $d$ derivative of that difference remains
strictly negative along the segment in parameters, while the
change in $q$ costs $O_L(R)$. This proves the bound.
Also $|d'-d|\le C T^2$ by the row estimates.

Compare the height at $b'$ with its old top witness. Moving
$q$ costs $O_L(R)$. The old $d$ derivative at $b'$ is at least
$-C(\rho+r)$ by the choice at $b_U$. The new height is therefore
at least
$$
       1+\rho-C_L R-C T^2(\rho+r)-C T^4 .
$$
This exceeds one for $\rho>K(R+T^4)$ with $K$ large.
If every selected limiting top abscissa differs from $u$,
the positive derivative at $b_U$ is bounded away from zero
by compactness. For $\rho=o(1)$ it stays positive throughout
the comparison at $b'$, so the height loss is at most
$C_L R$. Heights with a fixed positive excess already stay
strict. This gives the improved threshold in the statement.
In either case the second transverse comparison is necessary,
whether the probe has a full or a partial second row.

## Measuring gaps at a second outer point

For a given packet put $\lambda=t_U/t_Z$. Take the probability
on its $Z$ pairs by dividing their weights by $t_Z$, and denote
its expectation by an overline. In the $q=(x,e)$ coordinates
the mean of the unit $Z$ gradients satisfies
$$
        \bar\zeta_x\le-c_1\lambda,\qquad |\bar\zeta|\le C_2\lambda
                                                                  \tag{4}
$$
by the $x,e$ equations and the rates above. In the rest of the
proof we consider only packets in the integral (2).

Let $A(q)$ be the actual second outer support in the unnormalized
form $X_2-1+v q_2+e(Y_2-Y_{02})$. Its plane at an outer
point $o$ of a pair in our packet has coefficient vector
$$
             a_o=(\sigma\operatorname{sign}(\Lambda_\sigma)
                        q_2(o),\,Y_2(o)-Y_{02}).
$$
For each probe $q'$ set
$$
       L_o(q')=A(q')-A(q)-a_o\cdot(q'-q)\ge0.
$$
For each of the pairs outside the exceptional height range,
Taylor's formula and the comparison just proved give
$$
       L_o(q')\le -j(q)\zeta\cdot(q'-q)+C\|q'-q\|^2,
               \qquad j(q)=\sqrt{1+a_2^2+v^2}.
$$
In fact one tests the old inner point against the true new
outer position. Its unnormalized excess is the excess for
the old pair plus $L_o(q')$, and the derivative of the
former excess for the fixed pair at equality is $j(q)\zeta$.
For every remaining pair use $0\le L_o(q')\le C\|q'-q\|$
and bounded gradients. Their fraction is at most
$\delta_0\lambda$. We conclude that
$$
 0\le\overline{L_o(q')}\le
   -j(q)\bar\zeta\cdot(q'-q)+C\|q'-q\|^2+
                C\delta_0\lambda\|q'-q\| .                     \tag{5}
$$

Choose $0<\eta<1/4$ small in terms of (4), and $\delta_0$
sufficiently small. At any probe with $x'=x-h$, $h>0$,
$|e'-e|\le\eta h$, (4) and (5) give
$$
                         \lambda\le C_3 h .                     \tag{6}
$$
In particular a given packet with positive $\lambda$ cannot
have such probes at arbitrarily small $h$.

## Three probes on one scale

Set $h_0=L R$, with $L$ so large that $2C_1\le\eta L/2$,
and now take $K$ as in the comparison above. Use
$$
         h_n=2^{-n}h_0,\qquad \eta_n=\eta(1-2^{-n-1}),
                          \qquad n=0,1,\ldots .
$$
At each packet let $n$ be the first index at which there
is a trace pose with
$$
                |x'-x|\le h_n,\qquad |e'-e|>\eta_n h_n .        \tag{7}
$$
There is none at zero by the choice of $L$. An index exists
by (6) because every horizontal level occurs. At the previous
index all probes in that window have vertical displacement
at most $2\eta_{n-1}h_n$, so (6) gives $\lambda\le 2C_3 h_n$.
These classes are measurable. For example (7) is a countable
union of compact projections on using a positive closed
margin in the strict inequality.

Fix this $n$ and write $h=h_n$. Divide the band of possible
$x$ into intervals of length $h$. In each occupied interval
choose **one** reference packet at this index, with position
$q_0$. Take its witness $q_1$ from (7), and a probe $q_2$
at displacement $-2h$ in $x$ from $q_0$. These references
are the same for every packet of the class in this interval.
They satisfy
$$
 \begin{aligned}
 |q_1-q_0|+|q_2-q_0|&\le C h,\\
 |\det(q_1-q_0,q_2-q_0)|
     &\ge 2(\eta_n-\eta_{n-1})h^2=\eta\,2^{-n}h^2.              \tag{8}
 \end{aligned}
$$
For another packet in the same interval its position differs
from $q_0$ by at most $C h$ by the preceding index at the
reference packet. The three probes lie within $3h$ horizontally
of it. For the use of the comparison theorem one may take
its horizontal radius to be $2LR$ throughout, without changing
$C_1$. Choose the constant in the height range for this
enlarged radius. No extra probe near a mark is required.

By (5) the mean of the sum of the three gaps $L_o(q_i)$
is at most $C_4 h^2$. At least half the $Z$ weight therefore
has all three gaps at most $2 C_4 h^2$. Subtracting the gap
at $q_0$ gives, for $i=1,2$,
$$
          |a_o\cdot(q_i-q_0)-(A(q_i)-A(q_0))|\le 2C_4 h^2 .
$$
By (8) these two strips have intersection of area at most
$C 2^n h^2$ in the plane of $a_o$. This area bound is for
**all** packets of the class in the interval together.

## From the strips to pressure

All second outer points under consideration lie in a fixed
small free box about the second singleton. There only the
outer side of the second row is active. The upper boundary
is the graph in the base coordinates of $a_o$, filled up to
the graph, as in [the isolated graph argument](OSCILLATING_SUPPORT.md#exposing-the-two-signs-of-tilt).
The absolute Jacobian of the change of base coordinates is
one. In this box the second outer force has no opposing term
in the [vector pressure identity](FORCES.md#surface-area-and-force-transmission).
Its component along the outward $X_2$ axis is bounded below
per unit weight. The corresponding component of the perimeter
measure is just projected area by integration along that axis.
It follows that the integrated $t_Z$ for the class in this
interval is at most $C 2^n h^2$, counting the half of its
weight in the strips. This argument does not require a
pointwise bound on face densities or an injective choice
of outer points across packets.

Since $t_X\le C\lambda t_Z\le C h t_Z$, the first weight
costs at most $C 2^n h^3$ per interval. There are at most
$C T/h$ intervals. Summing over $n\ge1$ gives
$$
          C T\sum_{n\ge1} 2^n h_n^2=C T h_0^2\le C' T R^2 ,
$$
as claimed.

In the first free outer box the same pressure identity, now
for the first row, bounds the base area selected by (1)
by $3V$ times the integral of $t_X$ in the band. At a
differentiability point the slopes $t,d_1$ are the same
for all active planes there. If the exceptional mass had
the bound $O(Tr^2)$ for every choice of the band constants
and both signs, (2) would therefore give the forbidden area
hypothesis of the negative tilt test. Finally (3) follows
for the exceptional packets by the estimates before (4).
The argument does not control the cancellation of singular
forces at the inner points in (3).

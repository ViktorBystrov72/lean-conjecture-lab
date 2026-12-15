# A power bound for both horizontal rows

Use hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement)
with both line coefficients zero. No direction at a threshold is required. Use
[the inverse height functions](HEIGHT_WINDOWS.md), and put
$$
 L(P)=\max_i L_i(P),\qquad \omega(s)=\max_i\omega_i(s),\qquad
 \theta=1/\sqrt2,\quad x=\sqrt2-1 .
$$
**Theorem.** For sufficiently small positive arguments,
$$
                   L(P)\le C P^\theta,\qquad
                   \omega(s)\le C s^x .                         \tag{1}
$$
Two ideas matter here. The top projection determines a sign in
an estimate for the first transverse weight. A rectangle of fixed
relative height then avoids summing the inverse moduli before we
have any power bound for them.

## Projected area with one large margin

In the first free box write $X_1=1-f(q,l)$, $q=z-\alpha_1$,
$l=y-Y_{01}$. Fix positive $a<b$ and $\eta_0$. Take a band
$aT\le\sigma t\le bT$, $\sigma=\pm1$, and count base area at
differentiability points with $\Delta_1\ge\eta_0 t^2$. Write
$m=\omega_2(C_0 T)$ for a sufficiently large fixed $C_0\ge1$.
Suppose for all second slopes $v=t+ed$ in this band that
$$
       \Psi_2(v)+\Psi_2((1+\delta)v)\le C T n,\qquad 0<n=o(T)   \tag{2}
$$
for some fixed $\delta>0$. As usual $d=c$, $e=a_{\rm row}$,
$|d|+|e|=O(T^2)$. Then the area is at most
$$
                            C (T^2+n)m.                         \tag{3}
$$
For example one may take $n=T m$, increasing $C_0$ to cover the second
probe, by the
[single row translation estimate](ORDERED_PRESSURE.md#keeping-the-small-factor-in-the-opposite-support)
and the integrated low profile. On a gap (5) of
[the stopping comparison](HORIZONTAL_ENDS.md#a-comparison-in-a-rectangle)
with the band strictly inside its upper end we may take
$n=r\omega(Cr)$ by [the chord estimate](END_TRANSFER.md#extending-the-chord),
choosing $\delta$ small enough. Both estimates work in reverse order.

Use [the law with restricted endpoints](END_PRESSURE.md) and
[the moment equations](SWITCH_TORQUE.md#the-full-moment-equations).
The [projected area identity](HEIGHT_CHARGE.md#how-much-area-the-other-row-can-supply)
bounds the target area by $3V$ times the integral of $t_X$ on the
indicated packets. It also gives $\int t_Z\le CTm$ there. The
first transverse pairs have current height differences uniformly
separated from zero of sign $d$, since at their inner endpoints
$$
          d(Y_{01}-Y_1(b'))\ge\Delta_1-\Psi_1(t)\ge c T^2 .
$$
In particular $|d|\ge c T^2$ when $t_X>0$. A lower height pair
forces $d>0$ and excludes the upper label by the fixed low inner
witness, as in [the lower comparison](FLAT_ROW.md#two-refinements-for-the-height-pairs).
With no height weight, $X_y=0$ implies $t_X=0$.

### The packets with small mass at an end

At a gate point in either row, weak transverse failure gives
$-X_i-s_iq_i\ge-CT^2$. The inner support probes at $\pm KT$ with
large fixed $K$ yield $X_i\le CT^2$ and $|q_i|\le CT$. The same
probes give $T|q_i|\le X_i/K+o_K(T^2)$ everywhere. At every bottom
or top witness the original height lies within $CT^2$ of the
corresponding end since the height row differs from vertical by
$O(T^2)$.

If $t_L>0$, each bottom witness $p$ paired with a gate point $b'$
has current first projection of $p-b'$ at least $c x_p-CT^2$ by
these probes. Hence $L_x=-X_y\le-c t_X$ gives
$$
         t_X+\sum_L w x_p\le CT^2 t_L.
$$
At least half the lower mass lies at $x_p\le C'T^2$, hence
$|z_p-\alpha_1|\le CT$. The [end box estimate](END_PRESSURE.md)
with sides $CT^2,CT^2,CT$ bounds the integral of $t_L$ on these
packets by $CT^3$ and that of $t_X$ by $CT^5$.

Now let $t_U>0$ and put $Z_p^*=1-z_p$ at a top witness. Each upper
difference in the current third projection is at most
$-c Z_p^*+CT^2$, by the same probes. When $\Delta_2>2\Psi_2(v)$,
weak failure forces $e>0$, and all current second transverse height
differences are negative with magnitude bounded below. Indeed
$e(Y_{02}-Y_2(b'))\ge\Delta_2/2$ at the upper gate and at every
second inner equality, and $|e|\le C\Delta_2$. Thus
$$
       c t_Z\le-Z_y=U_z\le CT^2 t_U-c'\sum_U w Z_p^* .
$$
At least half the upper mass has $Z_p^*\le C'T^2$, hence
$|x_p-\alpha_2|\le CT$. The end box gives $\int t_U\le CT^3$ on
these packets. This suffices for (3) since $c t_X\le |U_x|\le C t_U$
and $m\ge T$.

### The remaining upper packets

Suppose $t_X,t_U>0$ and $\Delta_2\le 2\Psi_2(v)$. Now (2) gives
$\Delta_2+|e|\le CT n$. Every upper gate point $b'$ has
$$
            |x_{b'}-\alpha_2|\le C n,\qquad 1-z_{b'}\le CT n .
$$
Indeed $-X_2-vq_2\ge-CTn$ and comparison at $(1+\delta)v$ gives
the two bounds using $X_2\ge0$. On this family we also have
$$
       \int\sum_U w Z_p^*\le C(Tm+T^2)\le C'Tm,
               \qquad \int t_U\le C m .                         \tag{4}
$$
For the first use $U_z=-Z_y$, the upper difference estimate and
the integral of $t_Z$. For the second, above $Z_p^*=T$ divide the
first bound by $T$. Below it use the entire end strip of dimensions
$1,CT^2,T$ in the end box estimate. One can cover the strip by
finitely many boxes in the end neighborhood if necessary.

Let $p_0$ be a fixed top point with $z_{p_0}=1$ if one exists,
and otherwise any fixed top point. By [the end projection](HORIZONTAL_ENDS.md)
$x_{p_0}=\alpha_2$. Uniformly at the top witnesses,
$|Z_p^*-Z_{p_0}^*|\le C Z_p^*$. This is immediate in the corner
case, and otherwise $Z_p^*$ is bounded below by compactness.
Compare the maximizing height at $p$ to that at $p_0$ using the
unnormalized height row $(te-d,1+vt,-vd-e)$. We obtain
$$
   (d-te)(x_p-\alpha_2)\le(vd+e)(Z_p^*-Z_{p_0}^*) .
$$
Since $d-te$ has sign $d$ and magnitude at least $cT^2$,
$$
   \operatorname{sign}(d)(x_p-\alpha_2)\le C(T+n/T)Z_p^* .
$$
The projection of $p-b'$ on the first unit row, multiplied by
$\operatorname{sign}(d)$, is therefore at most
$C((T+n/T)Z_p^*+T^2+n)$. Use $c t_X\le\operatorname{sign}(d)U_x$
and (4). The integral is bounded by
$C((T+n/T)Tm+(T^2+n)m)$, proving (3).

## Selecting a whole height interval

Fix a large $K_0$ exceeding $4(1+C_d)$ where $|d|\le C_d t^2$.
There are small fixed $c_*,\eta>0$, $\eta<c_*<1$, with the following
property. For each fixed $0<\delta_0<1$ consider small $P>0$ such that
$$
                B_0=L(\eta P)\ge\delta_0 L(P) .                 \tag{5}
$$
Here $B_0$ is a height, not the upper band constant in the gap test.
Choose the order and the height sign realizing $B_0$. Reflect $l,d$
together if needed, so on the first graph $f(0,B_0)\le (\eta P)^2 B_0$.
This holds up to the supremum by continuity and integration of
the bounded right derivative below it. Estimate (3) counts either
sign of the physical tilt, so the reflection is only for graph tests.

In the fixed compact local rotation patch choose the largest $T=|t|$
with
$$
                |t|\le c_*P,\qquad A_1\le K_0 B_0 t^2 .        \tag{6}
$$
The set is closed. It has nonzero slopes by using a plane with an
inner endpoint at a differentiability height $0<l<B_0$ on $q=0$.
There $d=p(l)^2>0$, $A_1\le l d$ and $|t|\le C p(l)\le C\eta P$
by [the graph facts](NEGATIVE_TILTS.md). We choose $\eta$ small
enough relative to $c_*$.

Write $\tau$ for the sign of a maximizing slope. Use the rectangle
$$
       2K_0 T B_0\le\tau q\le3K_0 T B_0,
                       \qquad B_0/4\le l\le B_0/2 .             \tag{7}
$$
There $f\ge (K_0-C_d/2)T^2B_0$ by the chosen plane. At almost every
point take a realizing plane of slope $s$, tilt $d_s$ and intercept
$A_s$ with an inner endpoint. All such planes tend to the switch
uniformly by freeness. Positivity and the lower bound give
$$
     |s|\ge c_1 T,\qquad A_s\le 3K_0 T B_0|s|+C_d B_0 s^2/2
                            \le C_1 B_0 s^2 .                   \tag{8}
$$
The lower slope bound follows by comparing $3K_0 T |s|+C_d s^2/2$
with $(K_0-C_d/2)T^2$. Consequently $|d_s|\ge c_2 s^2$ for small
$P$, by the inner equality and $\Psi_1(s)=o(s^2)$.

In fact $|s|\le C_2 T$ for a fixed large $C_2$. Otherwise (8)
would give $A_s\le K_0 B_0 s^2$, forcing $|s|>c_*P$ by (6).
If $d_s<0$, positivity gives $c_2 s^2 B_0/4\le3K_0 T B_0|s|$.
If $d_s>0$, testing at $(0,B_0)$ and subtracting at the sample gives
$$
              c_2 s^2 B_0/2\le (\eta P)^2B_0+3K_0 T B_0|s| .
$$
Both are impossible for $3K_0/C_2<c_2/8$ and
$(\eta/c_*)^2<c_2/8$. Thus the constants $c_1,C_1,c_2,C_2$ can all
be fixed before $c_*$ and $\eta$.

## A common gap on each occupied side

For any occupied signed slope $s$ in (8), let $r_s<|s|$ be the last
crossing $\Phi_1(\sigma r_s)=r_s^2/8$, $\sigma=\operatorname{sign}s$.
It exists by [oscillation](OSCILLATING_SUPPORT.md) and
$\Phi_1(s)=o(T^2)$, and $r_s=o(T)$ uniformly. At a maximizer of the
centered support there, $c r_s\le\sigma q_*\le C r_s$,
$1-X_*\le C r_s^2$ and $|l_*|\le\omega(C r_s)$. Test the plane
of slope $s$ at that material point. By (8) this gives
$$
   c T r_s\le C r_s^2+C T^2\big(B_0+\omega(Cr_s)\big) .
$$
Use the [inverse height comparison](HEIGHT_WINDOWS.md#comparing-opposite-heights-at-a-prescribed-slope)
which holds on either horizontal row by the same test at twice the
inverse height. Thus $\omega(Cr_s)\le C'(L(P)+r_s/P)$.
Choose $c_*$ small enough to absorb the $T^2 r_s/P$ term, since
$T\le c_*P$. This choice is independent of $\delta_0$. Use (5)
after absorption to get
$$
                 r_s\le C_{\delta_0} T B_0 .                    \tag{9}
$$

For each occupied sign take the supremum of its sampled slope
magnitudes. It lies between $c_1 T$ and $C_2 T$, and at this
supremum $\Phi_1=o(T^2)$ by continuity and (8). The gap starts
at $r=C_{\delta_0} T B_0$ by (9), passes through the supremum and
extends beyond it by a fixed fraction of $T$ by the $O(T)$ local
Lipschitz estimate. Equivalently one can pass to limits of the two
normalized suprema along any proposed countersequence to choose
fixed bands. By the same inverse height comparison,
$\omega(Cr)\le C_{\delta_0}' B_0$. We can therefore take
$n\le C_{\delta_0}''T B_0^2$ in (2). At the sampled points
$\Delta_1\ge s^2/4$ for small $P$ by (8). Applying (3) on each
occupied sign and counting the entire rectangle yields
$$
          c T B_0^2\le C_{\delta_0}(T^2+T B_0^2)\omega(C T).
$$
Since $\omega(CT)\to0$, absorption gives
$$
                    L(\eta P)^2\le C_{\delta_0} P\omega(CP)     \tag{10}
$$
whenever (5) holds. The constant in the argument of $\omega$ may
be enlarged to a fixed one.

## Closing the power estimate

Take $\delta_0=\eta^\theta/2$ in (5). Without (5) we already have
$L(\eta P)\le\delta_0 L(P)$. We show $L(s)\le A s^\theta$ by
induction on the intervals cut out by $P_0,\eta P_0,\eta^2 P_0,\ldots$
for a small fixed $P_0$. Suppose the bound holds from $P$ up to a
fixed small upper limit containing $P^{1/(1+\theta)}$. The inverse
height comparison then gives for $A\ge1$
$$
              \omega(CP)\le C' A P^{\theta/(1+\theta)} .
$$
By (10) we have $L(\eta P)\le C''\sqrt A P^\theta$ when (5) holds,
since $2\theta=1+\theta/(1+\theta)$. Otherwise we have the same
desired bound from $\delta_0 L(P)$. Fix $A$ with
$C''\sqrt A\le A\eta^\theta$ and large enough for the initial
closed interval from $P_0$ to the upper limit. The step applies to
every $P$ in the last interval already covered, proving the first
bound of (1). One more inverse comparison gives the second, since
$\theta/(1+\theta)=x$.

## A signed version of the upper comparison

Write $X=x_p-\alpha_2$, $Q=x_{b'}-\alpha_2$, $Z=1-z_p$,
$Z_0=1-z_{p_0}$, $W=1-z_{b'}$ and $Y=y_p-y_{b'}$. The height
comparison in the proof of (4) yields the sharper inequality
$$
 \begin{aligned}
  &(d-te)\sqrt{1+d^2+t^2}\,n_x\cdot(p-b')\\
  &\qquad\le(d-te)(-Q+dY-tZ_0+tW)+e(1+d^2+t^2)(Z-Z_0).        \tag{11}
 \end{aligned}
$$
Indeed $vd+e-t(d-te)=e(1+d^2+t^2)$ since $v=t+ed$. This holds
for **every** choice of original top point $p_0$. In particular,
if $n=o(T^2)$ and $t d>0$, any top point with $Z_0>0$ excludes
these remaining upper packets with $t_X>0$. Divide (11) by
$|d-te|$ and use $|Q|=O(n)$, $W=O(Tn)$ and $|e|=O(Tn)$.
The signed first projection is at most $-|t|Z_0+o(T)$, whereas
$\operatorname{sign}(d)U_x\ge c t_X>0$. If there is a corner,
choosing $Z_0=0$ instead removes the entire term of size $T Z_0$
for either sign of $td$.

[HorizontalPower.lean](HorizontalPower.lean) checks the height inequality,
(11), the scalar weight estimates, the rectangle and absorption steps,
and the exponent identities and induction step. The existence of the
packet law, the graph projections and the selection of the scales are
used in the written proof.

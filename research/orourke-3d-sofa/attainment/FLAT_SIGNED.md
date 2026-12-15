# Integrating the first moment when the height product is one

Use hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement)
with $\kappa_1=k\ne0$, $\kappa_2=0$ and $kD=1$ as in
[the common direction calculation](FLAT_PARALLEL.md). For a slope
sign $\sigma$ let $E_-$ minimize $\sigma kx$ at $y=0$ and $E_+$
maximize it at $y=H$. These sets consist of material points.

**Theorem.** Fix $0<c_1<c_2$ and $\eta>0$. Suppose that at least one
of the following holds on the chosen sign.

* Every point in $E_-$ has $x>0$.
* Every point in $E_+$ has $z<1$.

Then on the second free graph the projected area satisfies
$$
 \operatorname{area}\{c_1T\le\sigma v\le c_2T,\ \Delta_2\ge\eta v^2\}
           \le C T\omega_1(CT)^{4/3}.                           \tag{1}
$$
The set is taken at differentiability points. In particular (1)
holds on any sign with $\Lambda_\sigma\ne0$ in
[the end alignment test](FLAT_FLUX.md), since a point at $z=1$
has $x=\alpha_2$. No gap in the first support is required.

If the condition holds on both signs, possibly by different tests,
then for all sufficiently small $s>0$,
$$
 \omega_1(s)\le C s^{3/8},\quad L_1(s)\le C s^{3/5},\qquad
 \omega_2(s)\le C s^{1/5},\quad L_2(s)\le C s^{1/4}.             \tag{2}
$$
This includes the case where the top misses $z=1$ altogether.

## Selecting the packets

Write $W=\omega_1(C_1T)$ for a large fixed $C_1$. Thus $T\le W=o(1)$.
If all selected bottom points have $x>0$, the
[one-sided comparison](FLAT_CHARGE.md#a-bound-with-one-tilt-sign)
gives $CT^2 W$, which suffices. In the other case, $E_-$ lies in
$x=0$, since $\sigma k\ne0$. The first line condition makes it
the singleton $(0,0,\alpha_1)$. Assume $z<1$ throughout $E_+$.

Use the [common packet probability](FORCES.md) for the original
trace. We will use a cutoff depending only on $t$, the first slope.
Take a fixed enlargement of the positive band $[c_1T,c_2T]$, still
bounded away from zero on the scale of $T$. Choose a function
$0\le\chi(t)\le1$ supported on this enlargement in $\sigma t$,
equal to one on the packets in (1), and supported on packets
satisfying $\Delta_2\ge c_* T^2$ for some fixed $c_*>0$. We can
take its Lipschitz constant at most $C/T$. Indeed multiply a band
cutoff, one on a slightly smaller enlargement, by a cutoff in
$W_2(\sigma t)/T^2$, zero below $\eta c_1^2/4$ and one above
$\eta c_1^2/2$. Here $W_2$ is the
[centered margin](SMALL_MARGIN.md#the-two-profiles) on this sign.
Use $v=t+O(T^3)$, the $O(T)$ Lipschitz bound for $W_2$ and
$W_2(\sigma v)=\Delta_2+o(T^2)$. Work only on the local rotation
patch, assigning zero weight to the rest of the trace.

On every packet in the support of this cutoff, $t_U=0$. Indeed
a positive upper weight would force $e>0$, absence of the lower
label and $Z_y\le0$ by the
[second height inequality](FLAT_CHARGE.md#a-bound-with-one-tilt-sign).
All upper differences have strictly negative current third component,
uniformly by [end selection](END_CORRECTION.md#selecting-the-ends),
$z<1$ on $E_+$ and $z\to1$ at the gate. This contradicts $Z_y=-U_z$,
even if $t_Z=0$.

All lower differences have third component $-k+o(1)$ by selection
of the bottom corner and the contact line at the threshold. Thus
$Z_y=L_z$ gives $t_L\le C t_Z$. When $t_Z>0$, all second transverse
height differences have sign $-\operatorname{sign}e$ and magnitude
bounded below. Consequently $t_L>0$, $ke>0$ and the second row is
full. In particular (4) of [the common direction calculation](FLAT_PARALLEL.md#projection-about-the-first-line)
holds with $u=\sigma v$. When $t_Z=0$ only first transverse terms
can remain.

## Keeping the first moment signed

Use the signed moment $\sigma n\cdot(P\times (o-b'))$ of each
transverse pair, with $P=(0,1,k)$ and the actual unit normal $n$.
Take the same convention for the lower pairs. Let $M_X,M_Z,M_L$
denote the sums within a packet, including the original weights.
Their sum is zero. For second endpoints put
$$
 G(o)=\frac{A_2+1-X_2(o)}{u^2}+\frac{|q_2(o)|}{u}+|Y_2(o)-Y_{02}|,
       \qquad G_Z=\sum_Z w G(o).
$$
For some fixed $c>0$ we have
$$
 M_L\ge -CT^2 t_Z,\qquad
 M_Z\ge cT G_Z-CT\sqrt{TW}\,t_Z .                              \tag{3}
$$
For the first bound use the lower estimate in
[the argument without a first gap](FLAT_MODULUS.md#a-packet-estimate-without-a-first-gap).
When $\sigma k>0$ the bottom comparison uses the corner itself,
and for $\sigma k<0$ the upper bound at the gate suffices.
For the second bound, (5), (6) and the negative height absorption
in [the common direction calculation](FLAT_PARALLEL.md) give
$$
 j M_Z\ge c' u G_Z-Cu\big(J_-+\Psi_2(v)/u^2\big)t_Z,
 \qquad j=\sqrt{1+v^2+e^2},\quad J_-=L_{2,-\operatorname{sign}k}(C_0T).
$$
Indeed (6) there uses only $\Psi_2(v)/u$ in place of its upper bound
$C\rho$. The coefficient of the negative height can be absorbed by
taking $C_0$ large first. By [the single plane test](FLAT_MODULUS.md#a-small-inner-support-from-a-single-outer-plane),
$\Psi_2(v)/u^2\le C\omega_2(CT)(A_2/u^2+J_-)$. Absorb the term in
$A_2/u^2$ using $G_Z\ge (A_2/u^2)t_Z$. Use $J_-\le C\sqrt{TW}$
with $C_1$ sufficiently large. This proves (3) also for packets
with $t_Z=0$, where both left sides vanish.

In first graph coordinates $q=q_1$, $l=Y_1-Y_{01}$, write
$$
 F(t)=\sqrt{1+(1+k^2)t^2}-1,\qquad H(q,l)=f_1(q,l)-F^*(q)
$$
using the local Legendre transform. On a small fixed box $H\ge0$.
Every sufficiently small slope occurs and its plane dominates
$tq-F(t)$ there, since $\Delta_1\ge c_*|d|$, the normalization
change is $O(|t|\,|d|)$ and $|l|$ is small. Write
$w_x=\sqrt{1+c^2+t^2}$ for the first normalization, with $c=d-kt$
in this expression. For fixed sufficiently large $K$ define
$$
 R_X=\sum_X \frac{w}{w_x}\,\sigma\big(F'(t)-q(o)\big)
                      \mathbf 1_{\{H(o)< K T^2W\}} .             \tag{4}
$$
All contributing endpoints lie in the box for small $T$. We claim
$$
            M_X+R_X\ge -CTW t_X-CT^2 t_Z.                       \tag{5}
$$
If $\Delta_1>2\Psi_1(t)$, the height gap at each first transverse
pair gives $t_X\le CTt_Z$ as in (5) of the argument without a
first gap. Every unweighted term on the left of (5) is $O(T)$,
including at the clipping level. Otherwise the inner and outer
estimates there give
$$
 |d|+\Delta_1\le CT^2W,\qquad |q(b')|\le CTW,\qquad
                   x_o-x_{b'}=1+O(T^2).
$$
Here the active plane gives $f_1(q,l)\le tq-F(t)+CT^2W$ at the
outer endpoint, so $K$ can be fixed to include every such point
strictly. After adding the term of (4), the numerator of the first
moment, apart from the common sign, is
$$
 F'(t)-(1+k^2)t-q(b')+(1+k^2)t(1-x_o+x_{b'})+kd(x_o-x_{b'}).
$$
This is $O(TW)$, proving (5). In particular the cutoff does not
require any bound on the variation of the set $\Delta_1\le2\Psi_1$.

## The graph integral and the area

The [projected measure identity](HEIGHT_CHARGE.md#how-much-area-the-other-row-can-supply)
on the first box gives
$$
 3V\int \chi(t) R_X\,d\mu=
 \int \chi(s)\,\sigma(F'(s)-q)\mathbf 1_{\{H<KT^2 W\}}\,dq\,dl,
                    \qquad s=\partial_q f_1.                   \tag{6}
$$
All contributing endpoints are accounted for because the cutoff
depends on the slope of this graph alone. The normal factor is
exactly $1/w_x$. The integrand vanishes almost everywhere outside
$|q|\le CT$, $|l|\le W$ by the first outer endpoint estimates, after
increasing $C_1$ if needed. Put $H_c=\min(H,KT^2 W)$ and
$s_0=(F')^{-1}(q)$. Almost everywhere on each horizontal line,
$$
 (F'(s)-q)\mathbf 1_{\{H<KT^2 W\}}=
 \left(\int_0^1 F''(s_0+z(s-s_0))\,dz\right)\partial_q H_c .
$$
At the clipping level the derivative of the clipped function is
zero almost everywhere on that level. As in the
[second graph integral](FLAT_FLUX.md#the-graph-integral), the
factor in parentheses times $\chi(s)$ has uniformly bounded variation
on the horizontal interval. Use the monotone right derivative for
$s$, monotonicity of $s_0$ and the total variation bound for $\chi$.
Integration by parts, including the endpoints, costs $O(T^2 W)$ per
line. Thus the absolute value of (6) is $O(T^2 W^2)$.

Write $G_*=\int\chi G_Z\,d\mu$ and $Z_*=\int\chi t_Z\,d\mu$.
Equations (3) and (5), moment balance and $T\le\sqrt{TW}$ give
$$
 cT G_Z\le R_X+CTW t_X+CT\sqrt{TW}\,t_Z .
$$
Integrate using (6) and $\int\chi t_X\,d\mu\le CTW$ by projection.
For any small $R>0$ we get
$$
 G_*\le C T W^2+C\sqrt{TW}\,Z_*,\qquad
                       R Z_*\le C T R^3+G_* .                  \tag{7}
$$
Indeed $G(o)\le R$ restricts the second endpoints to a rectangle of
sides $O(TR),O(R)$, so their weighted mass is at most $CTR^2$.
Take $R=W^{2/3}$. Then $\sqrt{TW}/R\le W^{1/3}\to0$ and
$TR^3=TW^2$. Absorption gives $G_*\le CTW^2$ and
$Z_*\le CTW^{4/3}$. The cutoff equals one on the desired band
and margin. Project back to the second surface to obtain (1).

## The height exponents

If (1) holds on both signs, start with $\omega_1(s)\le A s^x$ for
$A\ge1$ and $1/3\le x\le3/8$. A dyadic interval of height length
$w$ with $S/2<p_{2,\pm}\le S$ supplies area at least $c S w^2$ at
$|v|\asymp S$, $A_2=o(v^2)$ by
[the short interval test](HEIGHT_WINDOWS.md#short-intervals-of-the-height-variable).
Use (1) and sum over dyadic $S\le P$. Then use the inverse height
comparison and the [first row estimate](FLAT_ROW.md) exactly as in
[the modulus iteration](FLAT_MODULUS.md#iterating-the-exponents).
The successive bounds are
$$
 \begin{aligned}
 L_2(P)&\le C A^{2/3} P^{2x/3},&
 \omega_2(s)&\le C A^{2/3}s^{2x/(3+2x)},\\
 L_1(P)&\le C A^{1/3} P^{(3+4x)/(6+4x)},&
 \omega_1(s)&\le C A^{1/3}s^{(3+4x)/(9+8x)} .
 \end{aligned}
$$
The constants and the small domain are uniform as there, so take
$A$ covering the starting exponent $1/3$ and $CA^{1/3}\le A$.
The map $x\mapsto(3+4x)/(9+8x)$ is increasing on this interval,
with increment $(3-8x)(1+x)/(9+8x)$ and fixed point $3/8$. Passing
to the limit proves (2).

[FlatSigned.lean](FlatSigned.lean) checks the upper sign, signed
residual, clipping and mass comparisons, and exponent arithmetic.
The contact geometry and integration are written arguments. The
proof leaves open the sign where the selected bottom contains the
corner and the selected top meets $z=1$.

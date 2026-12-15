# An end alignment or two contacts on the first inner wall

Assume hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement).
As in [the horizontal row calculation](FLAT_ROW.md), take
$\kappa_1=k\ne0$ and $\kappa_2=0$. No inward direction is assumed.

**Theorem.** At least one of the following is necessary.

* Every material point with $y=H$ has $x=\alpha_2$.
* Both $(0,0,\alpha_1)$ and $(0,1,\alpha_1+k)$ belong to the body.

The proof uses signed integration on the second free graph directly
with the contact measure. This avoids moving material at the upper
height gate. We include a more local estimate which also applies
when both contacts on the first inner wall are present.

## Integrating the second transverse moment

Use the notation of [the second margin alternative](FLAT_CHARGE.md#a-gap-in-the-possible-margins)
and the original trace. Write
$$
 \Lambda_\sigma=\max_{m\in B,\ y_m=H}\sigma k(x_m-\alpha_2),
 \qquad \sigma\in\{-1,1\}.
$$
Fix $0<a<b<B_0$ and consider
$$
 \Phi_1(\sigma x)\le\gamma_1 x^2/4\quad (r\le x\le B_0T),
 \qquad r=o(T),\qquad T\downarrow0.
$$
Use $u=\sigma v$. On a fixed enlargement of $[aT,bT]$ inside
this gap we have $\Delta_1\ge cT^2$, since $t=v+O(T^3)$.
By [the estimate at selected cuts](CURVATURE_CUTS.md) we have
$$
       \Psi_2(\sigma u)\le C\rho u,\qquad
       \rho=r\omega_2(C_*r),\quad R=T\rho=o(T^2),
$$
with room for a further enlargement. Here
$\omega_i(z)=z+\max_{1-X_i\le z^2}|Y_i-Y_{0i}|$ on the body.
In the first alternative of the margin calculation,
$\Delta_2\le C\Psi_2(v)$, every second inner transverse endpoint
satisfies
$$
                  |q_2(b')|\le C\rho,\qquad X_2(b')\le CR.       \tag{1}
$$
Indeed $-X_2-vq_2\ge-CR$ by the equality and $|e|\le C\Delta_2$.
Use $X_2\ge0$ to bound $\sigma q_2$ above and compare with
$\Psi_2((1+\epsilon)v)$ to bound it below.

Let $\mu$ be the [common law on packets](FORCES.md#a-common-probability-on-balanced-packets).
Use subscripts on the weights $t_X,t_Z,t_L,t_U$ as in
[the moment equations](SWITCH_TORQUE.md#the-full-moment-equations).
Let $I$ consist of packets in the first alternative, on the local
patch with $aT\le u\le bT$. Suppose either

1. $\Lambda_\sigma>0$, or
2. $\Lambda_\sigma\ne0$ and $L$ pairs of positive weight are absent
   throughout the enlarged band.

We claim that
$$
      \int_I (t_X+t_U+T t_L)\,d\mu\ \le\ C R\,\omega_2(CT).       \tag{2}
$$
In case 2 every packet in the band is in the first alternative.
In particular this happens on both signs if either first contact
in the theorem is missing, by [the lower weight argument](FLAT_ROW.md#two-refinements-for-the-height-pairs).

Put $Q=\sigma q_2$, $F(u)=\sqrt{1+u^2}-1$, $j=\sqrt{1+v^2+e^2}$,
$w_x=\sqrt{1+c^2+t^2}$ and $\nu=(n_y)_x=kt+O(T^2)$.
For each packet in the enlarged band in the first alternative,
(7) of the margin calculation and $Z_x=-X_z$ give
$$
      \sum_Z w(F'(u)-Q(o))
         =\sigma(X_z/w_x-\nu Z_y)+O(\rho)t_Z .                 \tag{3}
$$
The errors are controlled by (1) and
$|F'(u)-u/j|\le CT e^2\le C\rho$. In particular the normalization
has no error of order $T^3$ independent of $\rho$.

Write $\delta=\operatorname{sign}\Lambda_\sigma$. Then
$$
       \delta\sigma(X_z/w_x-\nu Z_y)\ge c(t_X+t_U+T t_L).        \tag{4}
$$
For an upper packet, $L$ is absent, $X_y=U_x$ and $Z_y=-U_z$.
Each upper difference has current first component tending uniformly
to $\Lambda_\sigma/(\sigma k)$ by
[end selection](END_CORRECTION.md#selecting-the-ends) and the line
at the upper threshold. The first transverse differences have
height of one sign and magnitude bounded below, and
$X_z=k X_y+o(t_X)$ by [the first margin](FLAT_ROW.md#how-much-weight-can-reach-the-first-outer-graph).
Hence $t_X\asymp t_U$ and the $O(T)t_U$ term is absorbed.
With a lower pair, only case 1 is relevant. We have
$Z_y=L_z=(-k+o(1))t_L$ and $t_X\le CT^2 t_L$. Thus the leading
term on the left is $k^2\sigma t\,t_L$. With neither height type,
$X_y=Z_y=0$ and the common height sign forces $t_X=0$. This proves
(4) including vanishing weights.

## The graph integral

Take a cutoff $\chi(u)\in[0,1]$ equal to one on $[aT,bT]$ in the
first alternative and supported in the enlarged band, vanishing
on the second alternative there. It is a function of $u$ alone
with Lipschitz constant $C/T$. Indeed multiply a band cutoff by
one in $W_2(u)/T^2$ equal to one near zero and zero above a small
fixed positive level. Here $W_2(u)=F(u)-\Phi_2(\sigma u)$ has
Lipschitz constant $O(T)$ in the band. The alternatives are separated
by a fixed gap in this ratio since $kD>0$,
$W_2=\Delta_2+o(|e|)$ and $|e|\le C\Delta_2$. If the second
alternative is impossible use just the band cutoff.

On the second graph write $X_2=1-f(Q,l)$, $l=Y_2-Y_{02}$, so
$f$ is the maximum of $uQ+el-A_2$. At almost every base point
write $s=\partial_Q f$. Project the common vector measure onto
the second outer axis in the free box. All contributing endpoints
are outer endpoints of second transverse pairs, with projection
factor exactly $1/j$. The slope is $s=u$ there, and exceptional
sets have zero endpoint measure. Conversely all outer endpoints
of the selected packets lie in the box. It follows that
$$
  3V\int \frac{\chi(u)}j\sum_Z w(F'(u)-Q(o))\,d\mu
         =\int \chi(s)(F'(s)-Q)\,dQ\,dl .                       \tag{5}
$$
The left integrand is taken to be zero off the local patch. This
is [the projected area identity](HEIGHT_CHARGE.md#how-much-area-the-other-row-can-supply)
with a signed test. The right integrand vanishes almost everywhere
outside $|Q|\le CT$, $|l|\le\omega_2(CT)$ by the support comparisons
at outer endpoints. These comparisons also give
$\int\chi(u)t_Z\,d\mu\le CT\omega_2(CT)$.

On this rectangle put $H=f-F^*(Q)$ with $F^*$ the local Legendre
transform. As in [the signed graph estimate](OUTER_FLUX.md#the-scale-and-the-two-graphs),
$H\ge0$ since all small slopes occur, $\Delta_2\ge c|e|$ and
$|l|$ is small. Almost everywhere that $\chi(s)\ne0$ we have
$H\le C R$. Indeed the active plane has
$\Delta_2+|e|\le C R$ by the cutoff and the packet law, so
$f\le sQ-F(s)+C R$ there. Use $H_c=\min(H,C'R)$ with $C'$ larger.
At almost every point, with $F'(s_0)=Q$,
$$
    \chi(s)(F'(s)-Q)=
       \chi(s)\left(\int_0^1 F''(s_0+z(s-s_0))\,dz\right)
                                                 \partial_Q H_c .
$$
On each horizontal interval the multiplier has bounded variation
uniformly in both scales. The right derivative representing $s$
is nondecreasing, $\chi$ has uniformly bounded variation, and
the average of $F''$ is Lipschitz in its two bounded monotone
arguments. Integration by parts costs $O(R)$ including endpoint
terms, exactly as in [the line integral](OUTER_FLUX.md#a-signed-estimate-on-horizontal-lines).
No assumption on jumps of the slopes is involved. Integrating in
height bounds the absolute value of (5) by $C R\omega_2(CT)$.
The integrated error in (3) has the same bound. With (4) and
$1\le j\le2$ this proves (2).

When the second alternative is absent, projecting also on the
first free graph bounds its base area at $aT\le\sigma t\le bT$ by
$$
                  C T r\omega_2(C_*r)\omega_2(CT).              \tag{6}
$$
Use (2) on a slightly larger interval to allow $t=v+O(T^3)$.
When the second alternative is possible, (2) counts only the
stated packets. In case 1 it still gives (6) on **negative** first
tilts, since the other alternative requires $d>0$.

## From a single slope sign to a gap on both signs

Suppose now that either first contact in the theorem is missing
and some top point has $x\ne\alpha_2$. Choose $\sigma$ so that
$\Lambda_\sigma>0$. Estimate (6) holds on this sign for all first
tilts. All second margins in the alternative are small whenever
the first margin is bounded below on the quadratic scale.

Take the [paired patches in the first graph](FLAT_ROW.md#paired-patches).
Write their scale as $P\to0$ and their witness height magnitude as
$L_0$. On **each** sign there is a plane with
$$
       cP\le |t|\le CP,\qquad A_1\le C P^2 L_0,\qquad L_0\to0.
$$
Put $L=L_1(C_0P)$ with $C_0$ a sufficiently large fixed constant,
using the [inverse heights](HEIGHT_WINDOWS.md). We have $L\ge L_0/2$.
The following observation proves this and will be needed again.
If a material witness has $|l_*|=l_0>0$, $1-X_*\le C z^2$,
$|q_*|\le C z$ and $z\le C P l_0$, test a realizing plane at
$(0,l)$, on its height side and with $0<|l|<l_0/2$. Use a plane
with an inner endpoint at a differentiability height. Its tilt has
that height sign and magnitude at least $c s^2$ for its slope $s$,
since $A\le |d l|=o(s^2)$. Comparing at the witness gives
$$
                    c s^2 l_0\le C(z^2+|s|z).
$$
Thus $|s|\le C'P$ and the height derivative is at most $C''P^2$.
For the patch witness $z=P L_0$. All constants in this observation
can be fixed from the original patches and the fixed crossing level.

Use the plane of sign $\sigma$ on the rectangle
$$
          K P L\le \sigma q_1\le2K P L,\qquad
          L/4\le |l|\le L/2
$$
on a height side realizing $L$, with $K$ large and fixed. As in
[the rectangle calculation](TWO_ALIGNMENTS.md#a-plane-with-nonzero-end-derivative),
$f_1(0,l)\le (C_0P)^2 L$ and the plane gives
$f_1(q_1,l)\ge 2(C_0P)^2 L$. At almost every point a realizing plane
with inner endpoint has signed slope $s\ge cP$ by convexity,
intercept $A\le C Ls^2$ and tilt magnitude $\ge c s^2$. A tilt
opposite the height sign gives $s\le CP$ by positivity, and a tilt
of the same sign gives this by testing at the far height $L$ on
the axis. This step requires no estimate on the other slope sign.

All these slopes and the original patch slope of sign $\sigma$
have the same last crossing $r$ of
$\Phi_1(\sigma r)=\gamma_1 r^2/4$ below them. Indeed they are
comparable to $P$ and have $\Phi_1(\sigma s)=o(P^2)$ uniformly.
Use monotonicity, the upper limit one and continuity. Thus
$r=o(P)$, and the gap extends a fixed fraction of $P$ beyond
the supremum of the slopes by the $O(P)$ local Lipschitz bound.
With $N=\omega_2(C_*r)$ and $m=\omega_2(C_6P)$, (6) gives
$$
                       L^2\le C r N m .                         \tag{7}
$$
To apply a fixed band estimate when a supremum varies, pass in any
contrary sequence to a limit of the supremum divided by $P$ and
use the room just obtained. The constants can also be fixed by a
finite cover of the compact range of that ratio.

Moreover
$$
                   r\le C P(L+P N m).                           \tag{8}
$$
If $r/(PL)$ tends to infinity on a subsequence the original plane
has $A_1=o(Pr)$. The [forced rectangle](NO_ISOLATED_PAIR.md#a-forced-patch-of-surface)
then supplies area $\ge c r^2/P$ with slopes on the same sign,
comparable to $P$ and intercepts $o(P^2)$. Again the gap extends
beyond their supremum. Take $C_*,C_6$ large enough for both
rectangles. Estimate (6) gives $r\le C P^2 N m$ on this subsequence,
which proves (8) by contradiction. From (7) and (8),
$$
                 L\le C P N m,\qquad r\le C P^2 N m .           \tag{9}
$$

For the original patch plane of the other sign let $r'$ be its
last crossing. We have $r'\le C P L$. Otherwise on a subsequence
$A_1=o(P r')$ and the [crossing witness](NO_ISOLATED_PAIR.md#a-forced-patch-of-surface)
has height magnitude $l'\ge c r'/P$, horizontal coordinate
$O(r')$ and deficit $O((r')^2)$. The observation above with $z=r'$
gives $L\ge l'/2$, a contradiction. The required $C_0$ here uses
only the original patch constants, independently of the rectangle
constructed after fixing $L$.

By [the opposite height inequality](HEIGHT_WINDOWS.md#comparing-opposite-heights-at-a-prescribed-slope)
at $K_1P^2m$ we have $N\le C L_2(K_1P^2m)+C'N/K_1$. Choose
$K_1$ large and fixed, and write $B_0'=L_2(K_1P^2m)$,
$h=P^2m B_0'$. Thus $N\le C B_0'$. Equations (9) and the estimate
for $r'$ imply
$$
 L_1(C_0P)\le CPm B_0',\qquad
 \Phi_1(t)\le\gamma_1 t^2/4\qquad(Ch\le |t|\le cP).              \tag{10}
$$

## A contradiction on the second graph

We give the last step to specify which part of the
[largest slope argument](HEIGHT_CHARGE.md#the-largest-slope-below-the-cutoff)
is needed. Take $c_4<c/2$ and maximize $|v|$ over local balanced
packets with $|v|\le c_4P$ and $\Delta_2\ge(3/4)\gamma_2 v^2$.
The maximum $T_*$ exists by compactness and is positive by
[the planes exposed on the second height axis](OSCILLATING_SUPPORT.md#exposing-the-two-signs-of-tilt).
It is at most $C h$, since (10) and the absence of a first contact
exclude the second alternative, and $\Psi_2(v)=o(v^2)$.

Take the maximizing slope sign $\xi$ and the height side realizing
$B_0'$. On that side take the rectangle
$$
     3/2\le \xi q_2/(\gamma_2 T_*)\le5/2,\qquad
                   B_0'/4\le |l|\le B_0'/2 .
$$
The [full height calculation](HEIGHT_CHARGE.md#a-rectangle-of-full-height-order)
applies verbatim with $B=B_0'$ and $T=T_*$. It uses only
$f_2(0,\pm B_0')\le(K_1P^2m)^2 B_0'$ on the chosen side,
$T_*/B_0'=o(P)$, the maximizing plane and the definition of
$T_*$. In particular the gap and largest-slope argument there
are replaced by (10) and the preceding paragraph. Its inequalities
(9) and (10) give, at almost every point, a realizing plane in a
balanced packet with $|v|<16T_*$ and $\Delta_2\ge c' v^2$.

Since a first contact is missing, the
[reverse projected area estimate](FLAT_CHARGE.md#a-bound-with-one-tilt-sign)
holds for both tilt signs. Hence
$$
 c' T_* B_0'\le C T_*^2\omega_1(C T_*),\qquad
 \omega_1(C T_*)\le C\big(L_1(C_0P)+T_*/P\big)\le C' P m B_0'.
$$
The second inequality uses the opposite height inequality again.
After division by $T_*B_0'>0$ these bounds are incompatible as
$P\to0$. This proves the theorem.

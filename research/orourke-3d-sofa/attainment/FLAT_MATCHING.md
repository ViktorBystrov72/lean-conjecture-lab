# Matching the two first-row slopes at a common height

Use hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement)
with $\kappa_1=k\ne0$ and $\kappa_2=0$. Put $b=kD$ as in
[the horizontal row](FLAT_CHARGE.md). Define
$$
 M_1=\max_{B\cap\{x=0\}} y,\qquad
 A_* = \frac{M_1-Y_{01}}{Y_{01}-1}>0,\qquad \gamma=(1+k^2)/2.
$$
The strict inequality follows from the high bracketing contacts.

**Theorem.** If $0<b<1$ and some top point has $x>\alpha_2$, then
$$
                         b(2+4A_*)\le 1.                        \tag{1}
$$
Thus when $b>1/(2+4A_*)$ and the bottom contains a point with $x>0$,
every top abscissa equals $\alpha_2$. For this consequence use also
[the height comparison](FLAT_HEIGHTS.md#testing-the-top-of-the-tube)
for the minimum and for $b\ge1$. The implication (1) itself needs
no condition on the bottom.

The proof gives a profile restriction even for very small $b$.
Write $\sigma=\operatorname{sign}k$. There are scales $T\downarrow0$
with locally uniform limits for $s\ge0$
$$
 f_\pm(s)=\lim\frac{\Phi_1(\pm\sigma T s)}{T^2},\qquad
 \phi(s)=\lim\frac{\Phi_2(\sigma T s)}{T^2} .
$$
Let $s_\pm$ be the first positive equality $f_\pm(s)=\gamma s^2$,
with value $+\infty$ for an empty set. Then
$$
 \begin{gathered}
 f_+(1)=f_-(A_*)=0,\qquad s_+\ge 2,\qquad 2A_*\le s_-<\infty,\\
 \phi(s)=\frac{1-b}{2}s^2-C\quad(1\le s<s_+),\qquad
 b(1/2+s_-)\le C\le (1-b)/2 .                                  \tag{2}
 \end{gathered}
$$
In particular the second centered margin has a strictly positive
quadratic lower bound throughout that right interval. The argument
allows $s_+=+\infty$.

## Two slopes with the same limiting ratio

Use $q=\sigma q_1$, $l=y-Y_{01}$, $s=\sigma t$, $d=c+kt$ for the
first free graph $1-f(q,l)$, so each plane contributes $sq+dl-A$,
$A=A_1\ge0$. Until the final rescaling $s$ denotes this signed slope.
Take [upward crossings on this sign](FLAT_ROW.md#a-thicker-test-rectangle)
at $R\downarrow0$ after a gap starting at $o(R)$ at level $\gamma/4$.
The full oscillation on both signs allows this choice. Take a material
maximizer at $R$ with $q_0\asymp R$, $1-X_0=O(R^2)$, $l_0\to0$.
We have $P=R/|l_0|\to0$ and $R=o(P)$ by the same argument. Pass to
a subsequence with
$$
                        -q_0/(P l_0)\longrightarrow m\ne0.
$$
There are realizing planes, each with a transverse inner equality,
satisfying
$$
 s_+^0\asymp P,\qquad -s_-^0\asymp P,\qquad
 \frac{d_\pm^0}{P s_\pm^0}\to m,\qquad A_\pm^0=o(P R).          \tag{3}
$$
Here and below comparisons with $P$ use constants independent of
the displacement subsequently sent to zero.

To prove (3), move the [paired samples](FLAT_ROW.md#paired-patches)
closer to the segment from zero to $(q_0,l_0)$. Fix a small
$\lambda>0$, let $\lambda/4\le\theta\le\lambda/3$ and sample
$(\xi q_0,\theta l_0)$ with either $\delta\le\xi-\theta\le2\delta$
or $\delta\le\theta-\xi\le2\delta$, where $0<\delta<\lambda/32$.
Take the limit in $R$ first. Write $H'=s q_0+d l_0$. The witness
and sample give
$$
 H'-A\le C R^2,\qquad 0<f=\theta H'+(\xi-\theta)s q_0-A .        \tag{4}
$$
For fixed $\delta$ almost every sample, up to a set of relative area
$o(1)$, has a plane with inner equality, sign of $s$ equal to the
sign of $\xi-\theta$ and $|s|\asymp P$.

Here are details of the uniformity. A wrong sign gives
$|s|\le C_\delta R$ by interpolation in (4). Negative slopes of this
size contradict $f\ge c_\lambda R^2$ since $|d l_0|=o_\delta(R^2)$.
All positive slopes at most $J R$ for any fixed $J$ together cover
$o(R^2)$, by [the small slope argument](FLAT_ROW.md#paired-patches).
Indeed they are at least $c_\lambda R$, and $A\le C\lambda R s+o_J(R^2)$
excludes slopes at and above a fixed multiple of $R$ just below the
crossing by monotonicity of $\Phi_1(\sigma s)/s$ and the local slope
bound. Below that multiple use the gap and (3) of the first-row
estimate. The samples have area comparable to $\delta R|l_0|$.
For the remaining positive slopes take $J$ sufficiently large, also
covering the wrong-sign bound. Subtract the sample from the witness
to get $(1-\xi)s q_0+(1-\theta)d l_0\le C R^2$. Thus $d l_0\le-c sR$
and $s\ge cP$. For negative slopes positivity directly gives
$\theta d l_0\ge\xi |s|q_0$ and $|s|\ge cP$. In both cases
$A=o(s^2)$, so $|d|\ge c s^2$ by the inner equality and
$\Psi_1(t)=o(t^2)$. Positivity for positive slopes and the witness
comparison for negative slopes now give $|s|\le C P$. These last
constants use only the fixed bounds on $\theta,\xi$ and their ratio.
Finally (4) gives $|H'|+A\le C_\lambda(R^2+\delta P R)$ since
$\theta$ stays away from zero and one. A diagonal choice proves (3).

## Enlarging the samples without losing the ratio

For each sign take the last crossing of level $\gamma/4$ below
$|s_\pm^0|$ on that sign and let $r$ be the larger of the two
crossing radii. We have $R\le r=o(P)$ by (3), the centered support
comparison and monotonicity. In particular there is a gap on both
signs from $r$ to $c_0P$ for fixed small $c_0>0$. Put $L=r/P$.
For every fixed $J>0$, all material with $1-X_1\le J r^2$ satisfies
$$
                 |l|\le C_J L,\qquad q+mP l=o(r).              \tag{5}
$$
Indeed $|q|\le C_J r$ by probing the two centered supports at $\pm r$.
Use both planes in (3). The tilts have opposite signs and magnitudes
comparable to $P^2$, giving the first estimate. Divide the two
inequalities by their signed slopes and use $r^2/P=o(r)$ and
$A_\pm^0/P=o(r)$ to squeeze the linear expression in (5).

We record the estimates needed at this choice of $L$,
$$
 \omega_1(Jr)+\omega_2(Jr)\le C_J L,\qquad
 \Psi_1(t)\le C |t|r L\quad (|t|\le c_0P).                       \tag{6}
$$
The first modulus follows from (5). The proof of (4) in
[the two-probe estimate](FLAT_HEIGHTS.md#two-probes-and-a-small-box)
now applies directly to give the inner estimate. On either sign it
continues up to any fixed multiple of $P$ to which the first gap
extends, with any fixed upper fraction strictly less than one in
that gap. For the second modulus use the proof of (2) there with
this $L$. To spell out the substitution, its use of the inverse
first height was to bound $\omega_1(Jr)$ and $r/P$ by $C_J L$.
The end boxes then give (6) of that proof at $Kr\le S\le cP$ on
$kt>0$. [Below the gap](FLAT_HEIGHTS.md#below-the-gap) the estimate
$CT L$ uses just $\omega_1(C T)\le C'L$, $T\le C r=CPL$ and the
inner estimate above, including for a singleton bottom. For $b<1$
the [last small slope rectangle](FLAT_HEIGHTS.md#a-rectangle-using-the-last-small-slope)
uses that estimate, $r=PL$ and the pointwise limit in
[the two-cut theorem](FLAT_CUTS.md) to give $L_2(cP)\le C L$.
The inverse height inequality yields $\omega_2(Jr)\le C_J L$.
Thus no comparability of $L_1(CP)$ with $r/P$ is needed.

Take a material witness $(q_*,l_*)$ at the crossing $r$, of either
sign. We have $|q_*|\asymp r$, $1-X_*\le C r^2$, and hence
$|l_*|\asymp L$ by (5). For $1/4\le\theta\le1/2$ and
$\delta r\le w\le2\delta r$ with $\delta>0$ fixed small use the strip
$$
                         (q,l)=(\theta q_*+w,\theta l_*).
$$
Its area is $\asymp\delta r L$. The positive plane of (3) gives
$f\ge c P w$ for late indices by (5). For each realizing plane
interpolation gives $f\le C r^2+s w$. Hence $s\ge c'P$ for late
indices. Almost everywhere take a plane with an inner equality.
Then $A\le C(s r+s^2 L)=o(s^2)$ and $|d|\ge c s^2$. If $d l_*<0$
use positivity to obtain $|d|L\le C s r$. Otherwise subtract the
sample from the witness to get $(1-\theta)d l_*\le C(s r+r^2)$.
In both cases $s\le C P$. Repeating (4) with $s w$ in place of
$(\xi-\theta)s q_0$ now gives
$$
             \left|\frac{d}{s P}-m\right|\le C\delta+o(1),
             \qquad A\le C(\delta P r+r^2).                     \tag{7}
$$
All these strips have slopes in the same fixed band of order $P$.
On the positive sign the gap extends beyond the occupied slopes by
a fixed multiple of $P$. Indeed $\Phi_1(\sigma s)=o(P^2)$ there.
Use monotonicity between those slopes and $s_+^0$, then the $O(P)$
local Lipschitz bound. One can pass to a limit of the supremum of
the occupied slopes divided by $P$ for each fixed $\delta$.

## Selecting a bottom witness

Assume $\max_{y=H}x>\alpha_2$, so $\Lambda_\sigma>0$. Use the
[packet law with end control](END_PRESSURE.md). Since
$\Delta_1\sim\gamma s^2$ on the strip, the
[margin alternative](FLAT_CHARGE.md#a-gap-in-the-possible-margins)
applies. The [signed flux bound](FLAT_FLUX.md#integrating-the-second-transverse-moment)
with (6) gives first transverse weight in the small second margin
case at most
$$
          C P r L\,\omega_2(CP)=o(r L).
$$
The cutoff can include $v=t+O(P^3)$ by the extension just proved.
In the other case $t_L\asymp t_Z>0$, $t_X\le CP^2 t_L$, $d>0$,
$ke>0$ and the first bottom corner belongs to the material.
For a bottom endpoint $z$ write $q_z=\sigma q_1(z)$. Comparison to
the corner as in (12) of [the top test](FLAT_HEIGHTS.md#testing-the-top-of-the-tube)
gives
$$
 x_z+\lambda s q_z+c_P y_z\le0,\qquad c_P\asymp 1/P,\qquad
 \lambda=1-\frac{e}{k t^2}+O(P),\qquad -C\le\lambda\le1-c .       \tag{8}
$$
Here $e=a$ in the frame coordinates. Its size is comparable to
$P^2$ by the second inner equality and the second margin lower bound.
For each fixed $J$ the lower endpoints with $|q_z|\le J r L$ lie
in a box with sides of orders $P r L,P^2r L,r L$ by (8) and the
line equation. Thus packets with all their positive lower weight
there supply at most $C_J P^3(r L)^2=o(r L)$ first transverse weight.
This uses individual endpoint control, even if a packet has several
lower branches.

For fixed $\delta$ the strip requires first transverse weight at
least $c\delta r L$ by projection. Hence one can select a packet
of the other case with a positive first weight on the strip and
some positive lower weight at $|q_z| >J r L$. Take $\delta\downarrow0$
and $J\to\infty$ diagonally after the strip estimates. Along the
selected sequence put $T=s=\sigma t\asymp P$. Then
$$
    d/(T P)\to m>0,\qquad q_z/(r L)\to+\infty .                 \tag{9}
$$
Indeed $d>0$ fixes the sign of the nonzero limit in (7).
For $q_z\le0$, testing (6) on the occupied sign at $T$ gives
$-T q_z\le x_z+C T r L$. By (8) we have $x_z\le(1-c)(-T q_z)$,
contrary to the selection. The inner estimate at $T$ also follows
directly from monotonicity between $T$ and $s_+^0$ and the proof
of (6), with constants uniform along the diagonal sequence.

## The two first-row heights

At the selected packet the first row is partial. Indeed a lower
branch with weak transverse failure has limiting height one, so
$d(Y_{01}-1+o(1))\ge\Delta_1-o(T^2)$ by the inner support bound.
A full row would violate the inequality at the fixed low contact.
In particular
$$
              (\gamma-o(1))T^2\le d(Y_{01}-1+o(1)).             \tag{10}
$$
At the negative plane of (3) we have $d_-^0<0$ by (9). The point at
height $M_1$ must satisfy its inner inequality, since $M_1>1$ by a
fixed amount. Hence
$$
          |d_-^0|(M_1-Y_{01})\le(\gamma+o(1))|s_-^0|^2.
$$
Divide by the respective slope magnitudes, using the same limiting
ratio $m$ in (3) and (9). After extraction,
$$
                       |s_-^0|/T\to a\ge A_* .                 \tag{11}
$$

Take the limits in the statement by local compactness of the
convex profiles with their quadratic bounds. From now on $s$ is
the scaled argument. Equations (3), (7) and the centered support
comparison give $f_+(1)=f_-(a)=0$. The profiles are nonnegative,
nondecreasing, convex and bounded above by $\gamma s^2$ for row
one and $s^2/2$ for row two. At a positive equality with a quadratic
majorant, convexity forces its tangent to support the profile there.
If $f_-(s)=\gamma s^2$, testing this tangent at $a$ gives
$0\ge\gamma s(2a-s)$. Thus $s_-\ge2a$ and likewise $s_+\ge2$.

For every fixed $0<v_0<s_-$ we may probe (6) at $t=-\sigma v_0 T$.
Indeed above the original short gap and up to this probe the
normalized first margin has a positive minimum by compactness,
using uniform convergence on intervals separated from zero. The
probe and (8) give
$$
         (v_0+\lambda) T q_z\le C_{v_0} T r L.
$$
By (9) we get $v_0\le\liminf(-\lambda)$. The full second row has
$eD\le\Delta_2$ and $\Delta_2/T^2\to1/2-\phi(1)$, since
$v=t+O(T^3)$ and the centered error is $o(T^2)$. Therefore
$$
                b(1+s_-)\le 1/2-\phi(1).                       \tag{12}
$$
This proves finiteness of $s_-$ and (1), keeping the factor two
from the tangent test. In particular the interval available for the
opposite probe is determined by a height ratio, independently of
the constants in the initial rectangles.

## The forced right interval

Put $a_*=1-b$ and $C=a_*/2-\phi(1)$. Now (12) gives exactly the
bounds for $C$ in (2), in particular $C>0$. Take the component
containing one of
$$
                 \{0<s<s_+:s^2/2-\phi(s)>0\}.
$$
On every compact subinterval both scaled margins have strictly
positive lower bounds. At any interior differentiability point
with $\phi'(s)\ne a_*s$, a [cut is available](FLAT_CUTS.md#a-cut-selected-by-a-derivative).
There must be one such point strictly to the left of one. Otherwise
integration of the derivative of the locally Lipschitz profile
gives $\phi(s)=a_*s^2/2-C$ throughout the left part. The margin
$b s^2/2+C$ precludes a positive left endpoint. Extension to zero
contradicts $\phi(0)=0$.

There can be no such point to the right of one in this component.
Together with the left cut it would remove a band containing all
realizations of the selected first graph point, since its slope
is $\sigma T$ and every realizing second slope is $\sigma T+O(T^3)$.
Here the point was selected at differentiability on the first graph.
The [strict gain argument](FLAT_BAND.md#connectivity-and-the-free-graphs)
works on that graph as well. Thus integration on the right gives
the formula in (2). Its strictly positive margin extends the
component up to $s_+$, including the possibility of an unbounded
interval. This completes the proof.

[FlatMatching.lean](FlatMatching.lean) checks the segment and strip
inequalities, the tangent and probe bounds, the height comparison
and the constants in (1) and (2). The graph, measure, compactness
and replacement arguments are written proofs. The conditions leave
open the aligned case and do not by themselves establish attainment.

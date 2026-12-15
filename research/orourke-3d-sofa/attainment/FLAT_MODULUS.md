# Power estimates when the height product is one

Assume hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement),
with $\kappa_1=k\ne0$, $\kappa_2=0$ and $kD=1$ in the notation
of [the bottom extremum](FLAT_EXTREME.md). We need no condition on
the top, no inward directions at the thresholds and no gap in the
first support. Use the [inverse heights and moduli](HEIGHT_WINDOWS.md).

**Theorem.** Write $a=(\sqrt3-1)/2$ and $b=2/\sqrt3-1$.
For all sufficiently small $s>0$,
$$
 \begin{aligned}
 \omega_1(s)&\le C s^a,& L_1(s)&\le C s^{1/\sqrt3},\\
 \omega_2(s)&\le C s^b,& L_2(s)&\le C s^{a/2}.
 \end{aligned}                                                   \tag{1}
$$
The main estimate is for the area on the second free graph. Fix
$0<c_1<c_2$ and $\eta>0$. At differentiability points take the
slope $v$ and the margin $\Delta_2$ of the realizing plane. Then
$$
 \operatorname{area}\{c_1T\le |v|\le c_2T,\ \Delta_2\ge\eta v^2\}
                  \le C T\omega_1(C T).                         \tag{2}
$$
Use base area in a fixed small free box. In particular the area
estimate from [the strict case](FLAT_EXTREME.md#applying-the-area-comparison)
extends to equality, even though the comparison $t_Z\le Ct_X$ in
that proof is unavailable.

## A small inner support from a single outer plane

Fix one sign $\sigma$ and write $u=\sigma v\in[c_1T,c_2T]$,
$K=|k|$, $\epsilon=\operatorname{sign}k$, $Q=\sigma q_2$,
$l=\epsilon(Y_2-Y_{02})$, $f=1-X_2$. Set
$$
       J_-=L_{2,-\epsilon}(C_0 T),\qquad W=\omega_1(C_1 T),
$$
where the two constants will be fixed large enough, first $C_0$,
then $C_1$. Here $W$ is a modulus, distinct from the width margins
$W_i$. By (4) of [the one-sided height bound](FLAT_CHARGE.md#a-bound-with-one-tilt-sign),
$J_-\le C\sqrt{TW}$ and $W\ge T$.

Consider any second outer plane of this slope with $ke>0$, where
$e=d_2$. We claim, uniformly,
$$
         \Psi_2(v)/u^2\le C\omega_2(C T)(A_2/u^2+J_-).            \tag{3}
$$
For $0<x\le u$ in the support of the curvature of the second
integrated low profile $B_2$ on this sign, (3), (4) of
[the two profiles](SMALL_MARGIN.md#the-two-profiles) give
$W_2(x)\le C B_2(x)=o(x^2)$. Indeed $B_2(x)\le |K_2|\Psi_2(\sigma x)$
on the fixed free interval $K_2$. No centering of gates is used.
A material maximizer of $\Phi_2(\sigma x)$ therefore satisfies
$$
          xQ-f\ge c x^2,\qquad c x\le Q\le C x,\qquad 0\le f\le Cx^2 .
$$
For the upper bound on $Q$ compare with $\Phi_2(2\sigma x)$.
At this point $uQ-f\ge cux$, by adding $(u-x)Q$. The given
outer plane implies
$$
         cux\le A_2+|e| l_-,\qquad l_-=\max(-l,0).
$$
The [opposite height test](FLAT_PARALLEL.md#charging-the-opposite-height)
applies to any material point, before using the outer equality.
It gives
$$
             l_-\le 2J_-+C\big(x^2/(C_0T)^2+x/(C_0T)\big).
$$
Since $|e|\le C u^2$, choose $C_0$ large and absorb the terms
containing $x$. Every such curvature point satisfies
$x\le C u(A_2/u^2+J_-)$. Take the last one $x_*$ up to $u$.
The curvature support accumulates at zero, so the last point
exists. The profile is affine from there to $u$, with
$B_2(u)\le u B'_{2,+}(x_*)$ also when $x_*=u$. The
[translation estimate with its height factor](ORDERED_PRESSURE.md#keeping-the-small-factor-in-the-opposite-support)
gives $B'_{2,+}(x_*)\le C x_*\omega_2(C x_*)$ by the second
free box alone. Use $\Psi_2(v)\le C B_2(u)$ to obtain (3).

## A packet estimate without a first gap

Use any balanced packet in the band and at the margin of (2).
For its second transverse endpoints put
$$
        G(o)=\frac{A_2+f(o)}{u^2}+\frac{|Q(o)|}{u}+|l(o)| .
$$
These quantities are uniformly bounded by the
[two support probes](FLAT_ROW.md#how-much-weight-can-reach-the-first-outer-graph).
We prove
$$
        \sum_Z wG(o)\le C\sqrt{TW}\,t_Z+C\sqrt W\,t_X.          \tag{4}
$$
The case $t_Z=0$ is immediate, as is $t_Z\le\sqrt W\,t_X$.
Otherwise $Tt_X/t_Z\le T/\sqrt W\to0$. The proof of
[the one-tilt estimate](FLAT_CHARGE.md#a-bound-with-one-tilt-sign)
now gives $t_U=0$, $ke>0$, $t_L\asymp t_Z$ and the bottom corner
$(0,0,\alpha_1)\in B$. More explicitly, an upper weight would
give $t_Z\le CT t_X$. In its absence $Z_y=L_z$ gives
$t_L\ge c t_Z$ and $|L_x|\le CT(t_X+t_Z)=o(t_L)$. The mean
bottom abscissa tends to zero, forcing the corner and
$L_z=(-k+o(1))t_L$. This proves the remaining claims by the
second height sign and boundedness of the diameter. As the second
row is full, testing the extreme in $D$ and a second inner
equality yields
$$
        c u^2\le |e|,\qquad |e|/K=eD\le\Delta_2\le(1/2+o(1))u^2.
$$

Use the projection about $(0,1,k)$ in
[the common direction calculation](FLAT_PARALLEL.md#projection-about-the-first-line).
For each lower pair, the signed expression (7) there is bounded
below by $-CT^2$. For $\sigma k>0$ the comparison with the corner
gives $x_m+s q_1(m)\le0$ exactly as there, while the gate value
is at least $-\Psi_1(s)$. For $\sigma k<0$ use instead
$x_m+s q_1(m)\ge-\Psi_1(s)$, and at the gate
$x_{a'}+s q_1(a')\le CT^2$ by weak transverse failure and the
first support probes. Here $s=t+O(T^2)$ is the auxiliary first
slope in that calculation. This argument avoids a bound on the
mean bottom abscissa of order $T^2$.

We next bound the total first transverse contribution in absolute
value by
$$
                  C T^2t_Z+C T\sqrt W\,t_X.                    \tag{5}
$$
Each of its terms before weighting is $O(T)$. If
$\Delta_1>2\Psi_1(t)$, every first transverse difference has a
height gap of one sign bounded away from zero by
$d(Y_{01}-Y_b)\ge\Delta_1/2$ and $|d|\le C\Delta_1$.
The line condition gives $|X_z|\ge c t_X$, while
$|X_z|=|Z_x|\le CTt_Z$. This proves (5) in this case.

Otherwise $\Delta_1+|d|\le C T^2 W$, by the first translation
bound $\Psi_1(t)\le C B_1(|t|)\le CT^2\omega_1(CT)$, applied on
the sign of $t$. At a first inner endpoint $b'$ the equality and
the two tests at $\pm 2|t|$ give
$|q_1(b')|\le CTW$ and $x_{b'}\le CT^2W$. In fact
$-x_{b'}-tq_1(b')\ge-CT^2 W$, while
$-x_{b'}+2|t|\,|q_1(b')|\le CT^2 W$. At an outer endpoint $o'$
put $F(s)=\sqrt{1+(1+k^2)s^2}-1$. Its plane gives
$$
 x_{o'}-1+t q_1(o')\ge F(t)-CT^2W .
$$
This uses $A_1=F_1-\Delta_1$ and the bound on $d$.
Use $\Phi_1(t\pm T\sqrt W)\le F(t\pm T\sqrt W)$ and the bounded
second derivative of $F$ to obtain
$$
         |q_1(o')-(1+k^2)t|\le CT\sqrt W .
$$
Indeed $F'(t)=(1+k^2)t+O(T^3)$. The first moment numerator is
$q_1(o')-q_1(b')+(kc-t)(x_{o'}-x_{b'})$. Now
$kc-t=-(1+k^2)t+kd$ and $x_{o'}-x_{b'}=1+O(T^2)$, proving (5).

Apply (5), the lower estimate, and (5), (6) of the common direction
calculation with $\Psi_2(v)/u$ in place of $C\rho$. After division
by $u$ and [absorption of the negative height](FLAT_PARALLEL.md#charging-the-opposite-height)
this gives
$$
       \sum_Z wG(o)\le C\big(J_-+T+\Psi_2(v)/u^2\big)t_Z
                                  + C\sqrt W\,t_X.
$$
All constants for the absorption can be fixed independently of
$C_0$ once it is sufficiently large. By (3) the term containing
$A_2/u^2$ on the right has coefficient tending to zero and can be
absorbed on the left. Now $J_-+T\le C\sqrt{TW}$, proving (4).

## Integrating the weights

Integrate on this band and margin with the common law, using
$Z_*$ for the integral of $t_Z$ and $G_*$ for the integral of
$\sum_Z wG(o)$. By [projection on the first graph](HEIGHT_CHARGE.md#how-much-area-the-other-row-can-supply),
$\int t_X\,d\mu\le CTW$ on this family. Thus
$$
             G_*\le C\sqrt{TW}\,Z_*+C T W^{3/2}.                \tag{6}
$$
For any fixed $M_0\ge1$, the part with $G(o)\le M_0\sqrt W$ lies
in the rectangle $|Q|\le c_2 T M_0\sqrt W$, $|l|\le M_0\sqrt W$.
Projection on the second graph bounds its weight by $C M_0^2 T W$.
The remaining weight is at most $G_* /(M_0\sqrt W)$. Substitute
this bound for $Z_*$ in (6) and absorb $C\sqrt T G_* /M_0$ for
small $T$. In particular, with $M_0=1$,
$$
                   G_*\le C T W^{3/2},\qquad Z_*\le C T W.
$$
Summing the two signs and using the reverse projection inequality
at differentiability points proves (2). This counts the whole graph
area in (2), even if the represented packet is not unique.

## Iterating the exponents

For either height sign a dyadic range $S/2<p_{2,\pm}\le S$ of
length $w$ supplies area at least $c S w^2$ as in
[the short height intervals](HEIGHT_WINDOWS.md#short-intervals-of-the-height-variable).
On this set $|v|\asymp S$ and $A_2=o(v^2)$, so (2) gives
$w^2\le C\omega_1(CS)$. Assume $\omega_1(s)\le A s^x$ with $A\ge1$
and $1/3\le x\le a$. Sum over $S=2^{-j}P$ to obtain
$L_2(P)\le C\sqrt A P^{x/2}$. Use
[the inverse height comparison](HEIGHT_WINDOWS.md#comparing-opposite-heights-at-a-prescribed-slope)
$\omega_i(s)\le C(L_i(P)+s/P)$ at $P=s^{2/(2+x)}$. Next apply
(1) of [the first row bound](FLAT_ROW.md) and the same comparison
for row one. The resulting estimates are
$$
 \begin{aligned}
 \omega_2(s)&\le C\sqrt A s^{x/(2+x)},\\
 L_1(P)&\le C A^{1/4}P^{(1+x)/(2+x)},\\
 \omega_1(s)&\le C A^{1/4}s^{(1+x)/(3+2x)}.
 \end{aligned}                                                    \tag{7}
$$
For the last step take $P=s^{(2+x)/(3+2x)}$.
All constants are uniform in the indicated exponent interval. To
keep a common domain, take the initial bound up to a fixed small
radius. All comparisons work on a smaller fixed radius independent
of $x$, since the exponents range over compact positive intervals.
On the intervening annulus boundedness gives the last estimate in
(7) after a fixed increase of $C$, using $A\ge1$.

The initial exponent $1/3$ follows from $L_1(P)\le C\sqrt P$
and the comparison at $P=s^{2/3}$. Choose $A$ to cover this bound
and $C A^{1/4}\le A$. The map $x\mapsto(1+x)/(3+2x)$ is increasing
and its iterates from $1/3$ increase to $a$. Take the pointwise
limit with this same $A$ and use (7) again. This proves (1).

[FlatModulus.lean](FlatModulus.lean) checks finite comparisons in
the support and moment estimates, the two absorptions and the
exponent identities. The geometric hypotheses and the measure
and iteration arguments are written proofs.

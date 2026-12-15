# One horizontal contact line and both slope signs

Assume hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement).
Use [proper reversal](END_CORRECTION.md#statement) if necessary to
put $\kappa_1=k\ne0$ and $\kappa_2=0$. In particular $q_2=x-\alpha_2$.
No direction at either threshold is assumed. Use the original trace
with all available labels. We use $\omega_i$ and the inverse height
functions $L_{i,\epsilon},L_i$ of [the height comparison](HEIGHT_WINDOWS.md).
Their definitions apply also to a horizontal line.

**Theorem.** On either side of zero the limit set of
$\Phi_1(t)/(\gamma_1 t^2)$ is $[0,1]$. For all sufficiently small $P>0$,
$$
                   L_1(P)^2\le C P\,\omega_2(CP).                \tag{1}
$$
In particular $L_1(P)=o(\sqrt P)$. There are two patches at
comparable slopes of opposite signs as specified below. These
conclusions concern the row with **nonzero** line coefficient.

## How much weight can reach the first outer graph

Use $X,Z,L,U$ and the corresponding weights $t_X,t_Z,t_L,t_U$ of
[the moment equations](SWITCH_TORQUE.md#the-full-moment-equations).
The sums use the current world frame, while $x,y,z$ on a material
point refer to the frame at the switch. Write $d=c+kt$, $e=a$,
$v=t+ac=t+O(t^3)$ and $h=|t|>0$. For any fixed $\eta>0$ and
all sufficiently close balanced packets,
$$
          \Delta_1\ge\eta h^2\quad\Longrightarrow\quad
                          t_X\le C_\eta h\,t_Z .                 \tag{2}
$$
Indeed each first transverse pair has
$d(Y_{01}-Y_1(b))\ge\Delta_1-\Psi_1(t)\ge\eta h^2/2$ at its
inner endpoint. Since $|d|\le Ch^2$ and its outer point tends
to the singleton, all current height differences have a common
sign and magnitude bounded below. The first line equation gives
$X_z=kX_y+o(t_X)$, hence $|X_z|\ge c_\eta t_X$.

At every inner endpoint of a second transverse pair and every
upper gate point the equality or weak failure gives
$-X_2-vq_2\ge-Ch^2$. Comparing with $\Psi_2(\pm Kh)=o_K(h^2)$
for arbitrarily large fixed $K$ gives $|q_2|=o(h)$ and then
$X_2=O(h^2)$. At a second outer endpoint use
$1-X_2\le |v|\,|q_2|+Ch^2$ and $\Phi_2(\pm 3h)\le Ch^2$ to get
$|q_2|\le Ch$ and $1-X_2\le Ch^2$. Since $q_2=x-\alpha_2$,
projecting the differences on $(1,c,t)/\sqrt{1+c^2+t^2}$ gives
$|Z_x|\le Ch t_Z$. Now use $X_z=-Z_x$. This proof allows either
height type and makes no assumption on a limiting weight.

For fixed $K,\eta>0$, the base area on the free first outer graph
of differentiability points with $0<|t|\le KT$ and
$\Delta_1\ge\eta t^2$ is at most
$$
                         C T^2\omega_2(CT)=o(T^2).               \tag{3}
$$
To see this integrate (2) against one [packet law](FORCES.md).
As in [the projected area argument](HEIGHT_CHARGE.md#how-much-area-the-other-row-can-supply),
the weight at the first graph dominates its base area divided by
$3V$. The unique slopes at differentiability points determine
$\Delta_1$. All second outer endpoints of the selected packets
lie in the free box with $|q_2|\le CT$, $|Y_2-Y_{02}|\le\omega_2(CT)$.
Their total weight is at most twice the area of this rectangle
divided by $3V$. The extra $T$ in (3) is from (2).

For (1) fix either height sign. A dyadic range $S/2<p_{1,\epsilon}\le S$
inside $(0,L_{1,\epsilon}(P))$ of length $w>0$ supplies a set
of area $\ge c S w^2$ with $cS\le |t|\le CS$ and $A_1=o(t^2)$.
This is [the short interval construction](HEIGHT_WINDOWS.md#short-intervals-of-the-height-variable)
through the comparison with the upper endpoint of that interval.
It uses the first graph, the inner equality and $|d|\le Ct^2$ only.
Thus $\Delta_1\ge\gamma_1 t^2/2$ and (3) gives
$w\le C\sqrt{S\omega_2(CS)}$. Sum over $S=2^{-n}P$, using
monotonicity of $\omega_2$ and positivity of the height derivative
away from zero. This gives (1).

## Two refinements for the height pairs

Still assume $\Delta_1\ge\eta h^2$. A lower pair forces
$d\ge c h^2$ by its weak transverse failure at $Y_1(b)\to1$.
A full first row is then impossible by testing at the fixed low
contact as in [the weight argument](HEIGHT_CHARGE.md#a-lower-bound-on-the-other-transverse-weight).
Thus $t_U=0$ in this case. We claim
$$
        t_L>0\quad\Longrightarrow\quad t_X\le C h^2t_Z .        \tag{4}
$$
For a lower pair write $m$ for its bottom point and $b$ for its
gate point. As above $x_b=O(h^2)$, $q_1(b)=o(h)$, now using
$\Psi_1(\pm Kh)$ and the first companion. In the current first
projection the difference is
$$
 \frac{x_m-x_b+t(q_1(m)-q_1(b))+d(y_m-y_b)}{\sqrt{1+c^2+t^2}}
                    \ \ge\ c' x_m-C h^2 .
$$
Use $h|q_1(m)|\le x_m/K+o_K(h^2)$ with $K$ large. As
$L_x=-X_y\le-c t_X$, this gives $t_X\le Ch^2t_L$ and
$\sum_L w_m x_m\le Ch^2 t_L$. The mean of $|q_1(m)|$ is $o(h)$
by the same inequality with arbitrarily large fixed $K$. Thus
$L_z=(-k+o(1))t_L$ by the limiting heights zero and one.
Since $Z_y=L_z$, we have $t_L\le C t_Z$, proving (4).

There is also a fixed $C_\eta$ such that
$$
                t_U>0\quad\Longrightarrow\quad
                            \Delta_2\le C_\eta\Psi_2(v).          \tag{5}
$$
Otherwise take a sequence with $\Delta_2>0$ and
$\Psi_2(v)=o(\Delta_2)$. At an upper gate point
$e(Y_{02}-Y_2(b))\ge\Delta_2-\Psi_2(v)$, hence $e\ge c\Delta_2$.
All second transverse height differences in the world frame
are then negative with magnitude bounded below, by the same
inner endpoint argument as in (2), reversing the height sign.
There is no lower pair. Thus $c t_Z\le-Z_y=U_z$. For a top
point $m$ and gate point $b$ in an upper pair, the current third
projection of $m-b$ is at most $-c'X_2(m)+Ch^2$, by
$h|q_2(m)|\le X_2(m)/K+o_K(h^2)$ and the bounds at $b$.
It follows that $t_Z\le Ch^2 t_U$ and that the weighted mean of
$X_2(m)$ is $O(h^2)$. The mean of $|q_2(m)|$ is therefore $o(h)$.
In the current first projection the difference has mean
$-kt+o(h)$, since $c=-kt+O(h^2)$, $y_m-y_b\to1$ and
$z_m-z_b$ tends to zero in mean absolute value. Hence
$c h t_U\le |U_x|=|X_y|\le C t_X$. Together with (2) this
gives $t_U\le Ch^2t_U$, impossible. This proves (5).

Without either height type we have $X_y=0$, so $t_X=0$. In
particular if $\Delta_2\ge\eta' h^2$ as well, (5) excludes the
upper type for small $h$ and (4) improves (3) to
$C T^3\omega_2(CT)=o(T^3)$ for the corresponding packets.
The latter statement concerns the part of the first endpoint
measure supplied by those packets, since a first graph point
need not determine the second row.

## A thicker test rectangle

By [oscillation](OSCILLATING_SUPPORT.md) both upper limits are one
and at least one lower limit is zero. Choose such a sign $\epsilon$.
Use the signed coordinates $s=\epsilon t$, $q=\epsilon q_1$,
$l=Y_1-Y_{01}$, $\phi(s)=\Phi_1(\epsilon s)$, $\gamma=\gamma_1$.
Write $A=A_1$ and $f=\max(sq+dl-A)$ as in
[the graph representation](NO_ISOLATED_PAIR.md#the-local-graph).
Set $\beta=1/4$. Take any sequence of crossings
$$
       \phi(R)=\beta\gamma R^2,\qquad
       \phi(s)\le\beta\gamma s^2\quad (r\le s\le R),
                    \qquad r=o(R),\quad R\downarrow0.           \tag{6}
$$
Such crossings exist by [convexity and the two limits](NO_ISOLATED_PAIR.md#finding-a-larger-slope-with-a-small-intercept).
At any material maximizer $(X_*,q_*,l_*)$ at $R$ we have
$c R\le q_*\le C R$, $0\le1-X_*\le C R^2$ and $l_*\to0$ by
comparison with zero and $2R$ and uniqueness at the singleton.

Fix small $\nu>0$. Use the rectangle
$$
                     \nu R\le q\le2\nu R,\qquad |l|\le R .      \tag{7}
$$
The graph satisfies $f\ge c q^2>0$ by the available slope
$q/(2C_0)$ with $A+|d|\le C_0 s^2$. All active slopes on (7)
tend uniformly to zero by freeness. Thus for fixed $\nu$,
$|dl|\le C_0s^2R=o(|s|q)$ for nonzero active slopes.
Since $A\ge0$, every active slope is positive and at least
$a_\nu R$ for a fixed $a_\nu>0$.

Choose $b<1$ close enough to one that
$\phi(s)\ge\beta\gamma R^2/2$ on $[bR,R]$, by the $O(R)$
one-sided derivative bound from convexity. At slopes in
$[a_\nu R,bR]$, (6) gives $\Delta_1\ge c t^2$, so by (3)
they cover only $o_\nu(R^2)$ of (7). The rectangle has area
$2\nu R^2$. Take a remaining differentiability point with
$s>bR$. There $A/s\le2\nu R+C_0 |s| R$. Let $\nu\downarrow0$
by diagonal extraction. Then $A=o(sR)$ and $s/R\to\infty$.
Indeed a bounded ratio on a subsequence would give
$\phi(s)=A+o(s^2)=o(R^2)$, contrary to the lower bound at $bR$
and monotonicity. Testing this plane at the material maximizer gives
$$
          C s^2 |l_*|\ge s q_*-A-(1-X_*)\ge c s R .
$$
Thus $|l_*|/R\to\infty$. The diagonal argument works inside any
proposed countersequence, including arbitrary choices of maximizers.

## Paired patches

Put $L=|l_*|$ and $P=R/L$. Then $P\to0$ and $R=o(P)$.
Use [the two rectangles](PAIRED_WINDOWS.md#two-rectangles-using-one-witness)
with $q=\xi q_*$ and $l=\theta l_*$. Each has area at least
$c_\lambda R L$ for each fixed small $\lambda>0$. That calculation
uses the bound on small positive slopes only for $a_\lambda R\le s\le bR$.
Here (3) and (6) give $o(R^2)=o(RL)$, which suffices. In detail,
interpolation at the witness bounds $f$ above by
$\theta(1-X_*)+(\xi-\theta)s q_*$. This excludes negative slopes
in the first rectangle using $f\ge c q^2$ and $|d|\le C s^2$.
It bounds positive slopes in the second by $C R$. In either
rectangle positive slopes at most any fixed $B R$ must lie in
$[a_\lambda R,bR]$ for sufficiently small fixed $\lambda$ and
late indices. For $s\ge R$ use $\phi(s)/s\ge\beta\gamma R$,
and for $bR\le s\le R$ use the lower bound at $bR$, comparing
with $A\le s q+O_B(R^2 L)$ in both cases.

After discarding these negligible sets with a sufficiently large
fixed $B$, the inequalities (6) of the two rectangles and the inner
equality there apply unchanged. They give two patches of base area
at least $c R L$ each, with $A\le C R P$, and respectively
$$
       c P\le s\le CP,\quad d l_*\le-cP^2L,\qquad
       c P\le-s\le CP,\quad d l_*\ge cP^2 L .                  \tag{8}
$$
In particular $A=o(s^2)$ on both. The intercept estimate
$A=\phi(s)+o(s^2)$ gives the missing lower limit on the opposite
sign. Continuity proves the asserted limit sets. Applying (3)
to either patch also gives
$$
                cP L^2\le C P^2\omega_2(CP),\qquad
                         L^3\le C R\omega_2(CP).                \tag{9}
$$
The estimate allows $L$ much smaller than $\sqrt P$.

[FlatRow.lean](FlatRow.lean) checks the scalar weight comparisons,
the cancellation in (9), and the derivative and wall bounds for
[the lower join](CURVATURE_CUTS.md#the-lower-join-at-fixed-second-tilt).
The limiting geometry, measure comparisons and graph arguments are
written proofs. This theorem alone does not exclude such a switch.

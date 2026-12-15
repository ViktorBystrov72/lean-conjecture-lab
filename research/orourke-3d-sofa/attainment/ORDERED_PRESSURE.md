# An area bound from an ordering of the upper gates

Use hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md), with
$\kappa_1\kappa_2\ne0$. We do not assume inward directions at the
thresholds. The estimate below also treats simultaneous height and
transverse loads at a threshold. It uses conditions on the two
ends of the body.

In the frame at the switch let
$$
 G=\kappa_1 x+\kappa_2 z,\qquad u=\alpha_2+\kappa_2,\qquad
 k=(u,H-1,1).
$$
For a sign $\sigma$ let $E_-,E_+$ be the minimizers on the bottom
and maximizers on the top, respectively, of $\sigma G$. Put
$\Lambda=\sigma(G(m)-G(k))$ for $m\in E_+$. Assume for this sign

* $\Lambda\ne0$ and $x_m\ne u$ for every $m\in E_+$,
* $x_m>0$ for $m\in E_-$, or the body misses $x=0,y=1$.

Use both labels wherever available. Work in a fixed free box at
the first singleton, with $(q_1,Y_1)$ as base coordinates. For
$0<a<b<B_0$ and $T\to0$, $0<r=o(T)$ assume
$$
       \Phi_1(\sigma s)\le \gamma_1 s^2/4
                          \qquad(r\le s\le B_0T).                  \tag{1}
$$
Let
$$
   \omega(s)=s+\max_{i=1,2}\ \max_{b'\in B,\ 1-X_i(b')\le s^2}
                                |Y_i(b')-Y_{0i}|.
$$
It is nondecreasing and tends to zero by uniqueness of the two
singletons.

**Proposition.** The base area of the differentiability points
of the first outer graph with $aT\le\sigma t\le bT$ is bounded by
$$
                           C T r\,\omega(Cr).                     \tag{2}
$$
The constants may depend on the body, the marked trace, the sign
and the fixed band parameters. There is no lower bound on $r/T$.

## Keeping the small factor in the opposite support

For each fixed $b'<B_0$ there is a constant $C_*$ such that
$$
       \Psi_2(\sigma s)\le C_* \rho s
             \quad(0\le s\le b'T),\qquad \rho=r\omega(C_*r).
                                                                    \tag{3}
$$
This is the [signed cut argument](SIGNED_CUTS.md) with the
dependence on the free box retained. In more detail, on its compact
low interval let $B_2$ denote the integrated convex envelope of
the full inner data. For all small $w$ the
[translation estimate](SINGLE_OUTER.md#a-centered-width-estimate-without-a-global-inward-hypothesis)
gives
$$
                  B'_{2,+}(w)\le C w\omega(Cw).
$$
Indeed, take full inner slopes up to $2w$ in that proof. Every
limiting outer loss point is on an outer plane of such a slope,
so $|q_2|\le Cw$ and $1-X_2\le C w^2$. The projected area is
at most $C w\omega(Cw)$. The right derivative at zero is zero.

The [inner chord iteration](INNER_CHORDS.md#iteration) starts
at a last cut of order $r$, hence with $B_2(s)/s\le C r\omega(Cr)$
there. The error inside the variance estimate is now bounded by
$C(r^6+B_2(s)^3)$, as proved in
[the signed cut estimate](SIGNED_CUTS.md#consequence-for-the-integrated-profile).
Thus the additive errors $C r^3/\sqrt{s}$ sum to $O(r^{5/2})$
and the product of multipliers stays bounded. Since $\omega(r)\ge r$,
the additive errors are absorbed. Monotonicity of $B_2(s)/s$
and the low interval bound on $\Psi_2$ give (3).

Fix $b'$ strictly above $b$, allowing room for all comparisons
below. In what follows write $R=T\rho$. Thus $R=o(T^2)$.

## Which packets can charge the first graph?

Use [one law on balanced packets](FORCES.md) with the original
closed labels. Take the notation $X,Z,L,U$ of the
[moment equations](SWITCH_TORQUE.md#the-full-moment-equations).
Here these letters denote types of pairs, with weights
$t_X,t_Z,t_L,t_U$. We call a packet selected when its rotation
is on the local patch in the specified band and $t_X>0$.
Write
$$
 x=\sigma\operatorname{sign}(\Lambda)v,\quad d=d_1,\quad e=d_2,
 \qquad y=x-e .
$$
The lowercase $x,y$ now denote angular parameters. Material
abscissas still have point subscripts. The three independent
coordinates are $(x,d,e)$ with the smooth change in the
[pressure strip calculation](PRESSURE_STRIPS.md#coordinates-and-labels).
We use $y$ to order poses. Every sufficiently small level of
$x$ and of $y$ occurs on the patch by the
[interval argument](TILTED_ROWS.md#statement-and-coordinates),
since $e=O(v^2)$. The two signs of approach suffice there.

For all selected packets the following assertions hold uniformly.

1. The label $D$ is present and $t_L=0$. For each $X$ pair its
   unit difference has $d$ derivative of sign $d$ and magnitude
   at least a fixed positive constant. Its other two derivatives
   tend to zero.
2. There are both $U$ and $Z$ pairs, and $t_X\le C t_U$.
   At least one $U$ pair has $d$ derivative of opposite sign
   to $d$ and magnitude bounded below by a fixed positive constant.
   All $U$ pairs have $x$ derivative $|\Lambda|+o(1)$ and $e$
   derivative at least $-o(1)$.
3. For $\lambda=t_U/t_Z$ we have $\lambda=o(1)$, and
   $|e|+\Delta_2\le CR$. In the second chart all $Z$ and $U$
   inner points satisfy $|q_2|\le C\rho$ and $0\le X_2\le CR$.
   Every $U$ inner height is $1+o(1)$ in that chart.

Here are the details. At each active $X$ pair,
$$
           \Delta_1+d(Y_1(b')-Y_{01})\le\Psi_1(t)=o(T^2).
$$
The gap gives $\Delta_1\ge cT^2$. Thus $|d|\ge c'T^2$,
the signed height separation is uniform, and the derivative
assertions follow by the two contact lines and the singleton
limit. For $d<0$, an $L$ pair is impossible because its inner
endpoint would have height $1+o(1)$ and would have to satisfy
the same displayed inequality. For $d>0$, an $L$ pair has
$d$ derivative strictly positive, uniformly, by the bottom
assumption and [end selection](END_CORRECTION.md#selecting-the-ends).
Indeed the limiting derivative is the bottom witness's abscissa.
Since $Z$ is independent of $d$, in either case the $d$ equation
requires a $U$ pair and hence $D$. Now the first row is full.
For $d>0$ use a fixed low inner contact at height $m_1<1$.
Fullness gives $P_1(m_1)\ge0$, so $P_1$ at height $1+o(1)$ is
at least $cT^2$, excluding $L$ in this case too.

As in [the rate computation](PRESSURE_STRIPS.md#rates-and-the-opposite-margin),
the limiting derivatives of the height difference for $U$ are
$(|\Lambda|,u-x_m,1-z_m)$ at a limiting top witness $m\in E_+$.
The limiting gate point is $k$ by the line condition. This proves
the stated bounds for $U$ using the $d$ equation and $x_m\ne u$.
Each $Z$ pair has $x$ derivative $o(1)$ by the second contact
line, and $e$ derivative $Y_{02}-Y_2(b')+o(1)$. The $x$ equation
forces $t_U=o(1)t_Z$, with $t_Z>0$. The $e$ equation gives
a $Z$ inner point of height at least $Y_{02}-o(1)$.
At this point and at the $U$ inner point,
$$
      \Delta_2+e(Y_2(b')-Y_{02})\le\Psi_2(v)\le CR.
$$
Use the former for $e\ge0$ and the latter for $e<0$, together
with $\Delta_2\ge c_*|e|$. This yields $|e|+\Delta_2\le CR$.
At all the indicated inner points $-X_2-vq_2\ge-CR$.
Use $X_2\ge0$ and (3) at $(1+\epsilon)v$ in signed coordinates
for small fixed $\epsilon>0$ to obtain the bounds on $q_2,X_2$.
These arguments also allow second row pairs charged through
a full label below the threshold.

## The ordered quantity

For this section write $\Delta=\Delta_2$, $Y_0=Y_{02}$ and
$Q=\sigma\operatorname{sign}(\Lambda)q_2$. Thus the second
inner comparison is
$$
             -X_2-xQ\le \Delta+e(Y_2-Y_0).
$$
Fix $1<Y_c<Y_0$. At a pose $i$ write
$$
             J_i=\Delta_i+(Y_c-Y_0)e_i+C_0\rho y_i.               \tag{4}
$$
Here and below a subscript on $\Delta$ denotes a pose, always
in row two. For any selected $i$ and any local trace pose $j$
with $y_j\ge y_i$ in a slightly larger band, we claim
$$
                            J_j\ge J_i+c|e_j-e_i|.                \tag{5}
$$
Choose $C_0$ large, independent of $T,r$. In particular on
the selected poses $J$ is nondecreasing in $y$ and $|J|\le CR$.

If $\delta e=e_j-e_i\le0$, take the high $Z$ endpoint at $i$
found above. The second transverse test at that point remains
compulsory at $j$ since its height is separated above one.
Subtract the equality at $i$ from the inequality at $j$ to get
$$
 \Delta_j-\Delta_i+(Y_c-Y_0)\delta e
           \ge (Y_c-Y_2(b'))\delta e-C\rho|x_j-x_i|.
$$
This gives (5), since $|x_j-x_i|\le y_j-y_i+|\delta e|$.

If $\delta e>0$, take the $U$ pair at $i$ with the strict
$d$ derivative in assertion 2. Its inner point must satisfy
the transverse test at $j$ as well. This is automatic if $A$
is present there. Otherwise $D$ is present and the first
width is full at $j$. Use one old $X$ pair, with difference
one at $i$ and at most one at $j$. Its derivatives along the
parameter segment give
$$
      \operatorname{sign}(d_i)(d_j-d_i)
                     \le o(1)(|x_j-x_i|+|\delta e|).
$$
The estimates on the derivatives persist along that segment
for the fixed pair by smoothness and the uniform strict sign.
The same applies to the old $U$ pair with the opposite $d$
sign. Its height difference at $j$ is at least
$$
        1+(|\Lambda|-o(1))(x_j-x_i)-o(1)|\delta e|>1,
$$
because $x_j-x_i=y_j-y_i+\delta e\ge\delta e$. This uses
the old witness, which suffices. Subtract the *weak failure*
of the transverse inequality at $i$ from the required test
at $j$. The preceding display for $\Delta_j-\Delta_i$
again holds, now with $Y_2(b')=1+o(1)$ and $\delta e>0$.
This proves (5).


## A decrease just before a loaded pose

Use
$$
 F(x,e)=\sqrt{1+v^2+(e-\kappa_2 v)^2}-1,\quad A=F-\Delta,\quad
 g_i(o)=F_x(x_i,e_i)-Q(o).
$$
At each second outer point $o$ at $i$ the supporting affine
function in $A$ has coefficients $(Q(o),Y_2(o)-Y_0)$.
Consequently every comparison pose $j$ satisfies, with
$\delta x=x_j-x_i$,
$$
 \Delta_j-\Delta_i\le g_i(o)\delta x+
     (F_e(x_i,e_i)-Y_2(o)+Y_0)\delta e+C(\delta x^2+\delta e^2).
                                                                    \tag{6}
$$
The coefficient of $\delta e$ tends uniformly to zero.

For any trace pose at $|x_j-x_i|\le C_1\sqrt R$ we have
$|e_j|+\Delta_j\le C_2 R$. Indeed, the centered margin
$W_2$ is comparable to $\Delta$ and at most $CR$ at $i$.
Use [its quadratic upper estimate](SMALL_MARGIN.md#the-two-profiles).
The same conclusion holds for $|y_j-y_i|\le C_1\sqrt R$.
In that case first obtain
$|e_j|\le C(R+(y_j-y_i)^2+e_j^2)$ and absorb the last term.
The comparisons are inside the larger band since $\sqrt R=o(T)$.
Taking probes at $\delta x=\pm\sqrt R$ in (6) gives
$|g_i(o)|\le C\sqrt R$ for all outer points at $i$.

Average over the $Z$ pairs of this packet with weights divided
by $t_Z$, using a bar for the average. For the unit differences
let $\zeta=(\zeta_x,\zeta_e)$ be the two derivatives. At equality
the exact formulas, with $j_0=1+F(x_i,e_i)$, are
$$
 j_0\zeta_x=-g_i(o)-Q(b'),\qquad
 j_0\zeta_e=Y_2(o)-Y_2(b')-F_e(x_i,e_i).
$$
The $x,e$ equations and assertions 1–3 give
$\bar\zeta_x\le-c\lambda$ and $|\bar\zeta|\le C\lambda$.
In particular
$$
    c\lambda-C\rho\le\bar g_i\le C(\lambda+\rho),\qquad
                         \lambda\le C\sqrt R.                   \tag{7}
$$

Choose a large fixed $K$ and consider $\lambda>K\rho$.
For a small fixed $\tau>0$ take **any** probe $p_i$ at
$y_{p_i}=y_i-\tau\lambda$. We claim
$$
       e_{p_i}>e_i,\qquad
       J_i-J_{p_i}\ge c_\tau\lambda^2+c'|e_{p_i}-e_i|.            \tag{8}
$$
All these probes have $|e_{p_i}|+\Delta_{p_i}\le CR$ by (7).
Thus $|\delta e|\le CR=O(T\rho)=o(\lambda)$.
If $\delta e\le0$, take a $Z$ inner point $b_H$ of greatest
$Y_2$ among the positive weights. It remains strictly high.
Compare this point with **every old outer point** of the
$Z$ pairs. These are all equalities at $i$ and required
inequalities at $p_i$. In the unnormalized comparisons,
replacing every inner point by $b_H$ changes the average
$x$ derivative by at most $C\rho$, and can only decrease
the average $e$ derivative. Therefore
$$
   0\ge (j_0\bar\zeta_x+O(\rho))\delta x
               +j_0\bar\zeta_e\delta e-C(\delta x^2+\delta e^2).
$$
Since $\delta x=-\tau\lambda+\delta e$, the right side is
positive for $K$ large, $\tau$ small and $T$ sufficiently small.
This proves $\delta e>0$. Average (6), use (7), and add the
other two increments in (4). The term $(Y_c-Y_0)\delta e$
absorbs the $o(1)\delta e$ errors and $O(\lambda)\delta e$.
The linear decrease of order $\tau\lambda^2$ absorbs the
quadratic error $O(\tau^2\lambda^2)$ after decreasing $\tau$.
This proves (8).


## Covering the selected packets

Let $M(y)$ be the running supremum of $J$ on selected packets
with coordinate at most $y$, adjoining a constant $-C_3 R$
below all the selected values and all the probe values in (8).
Its total increase is at most $CR$. At a selected coordinate
it equals $J$ by (5). At the probe coordinate it is at most
$J_{p_i}$, also by (5).

First consider the packets with $\lambda>K\rho$. Give each
the closed interval
$$
         I_i=[y_i-h_i,y_i+h_i],\qquad h_i=\tau\lambda_i.
$$
Choose countably many of these intervals of bounded multiplicity
so that every packet has its center in a chosen interval with
$\lambda_i\ge\lambda_{\rm packet}/2$. For example process
decreasing dyadic size classes, choosing a center still uncovered
until no such center in this class remains. Each class terminates
by separation on a bounded interval. At a given point, among
the intervals containing it with centers on the same side, all
selected after the first have to be in its size class. Indeed
a smaller radius from a later class would put the new center
inside the first interval. Within one class the separation of
centers is at least half the upper radius. This bounds the
multiplicity. Packets can be assigned to the first covering
interval meeting the ratio bound, a Borel rule.

For a chosen interval use
$$
 D_i=M(y_i+h_i)-M(y_i-h_i)\ge c_\tau\lambda_i^2,\qquad
                         \sum_i D_i\le CR.                       \tag{9}
$$
The lower bound uses (8). The sum follows by ordering the
endpoints of each finite subcollection and using bounded
multiplicity. No continuity of $M$ is required.

For an assigned packet at $j$ the differences between $i,j$ in
$e,\Delta$ are bounded by $CD_i$. Indeed $|J_i-J_j|\le D_i$,
(5) controls $e$, and $\rho h_i\le C D_i$. The same bounds
hold between $i,p_i$ by (8) and (4). All those changes in
$e$ are also $O(R)=o(h_i)$. We use one of two comparisons
in (6), **starting from $j$**.

* If $y_j\ge y_i-h_i/2$, the probe $p_i$ is to the left,
  with $x$ displacement negative of magnitude comparable
  to $h_i$. Thus $g_j(o)\le C D_i/h_i$ for every outer point
  of this packet.
* Otherwise $i$ is to the right by a comparable amount in
  $x$, and $g_j(o)\ge-C D_i/h_i$ for every such point.

In both cases the quadratic error is $O(h_i^2)=O(D_i)$.
By (7), $|\bar g_j|\le C h_i\le C' D_i/h_i$. The one-sided
bound and this mean bound imply
$\overline{|g_j|}\le C'' D_i/h_i$ by splitting into positive
and negative parts. At least half the $Z$ weight therefore has
$$
                  |Q(o)-F_x(x_i,e_i)|\le C D_i/h_i .
$$
Here smoothness changes $F_x$ by at most $C h_i$.
This is a **common strip** for every assigned packet. The other
base coordinate $Y_2(o)$ is bounded. As in the
[free graph pressure calculation](PRESSURE_STRIPS.md#from-the-strips-to-pressure),
the integral of $t_Z$ on all assigned packets is at most
$C D_i/h_i$, using the outward component in the free outer box.
Since $t_X\le C\lambda_j t_Z\le C' h_i t_Z$, the integral
of $t_X$ on the class is at most $C D_i$. Sum (9).

For $\lambda\le K\rho$ use just $|Q(o)|\le CT$ by (6) and
the bound on $g_i$. The same projection gives an integral
of $t_Z$ at most $CT$, so that of $t_X$ is at most $CT\rho$.
In total we have $O(R)$ for the first weight. The first free
outer graph has the indicated area at most $3V$ times this
integral, by the same force identity and uniqueness of the
active slopes at differentiability points. This proves (2).
No estimate on an inner pressure density was used.

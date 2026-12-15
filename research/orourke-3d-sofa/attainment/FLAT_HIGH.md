# A high contact on the horizontal inner line

Assume hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement)
with $\kappa_1=k\ne0$ and $\kappa_2=0$. Use the original normalized
trace, including both full transverse walls and both redundant gates
at a switch. A strictly inward direction at a material point must
strictly improve every active branch, including both at a tie.

**Theorem.** There is a material point on $z=1$, $x=\alpha_2$ with
$Y_2\ge Y_{02}>1$ at which there is no strictly inward direction.
There is no restriction on $kD$, on the ends or on the other
threshold. For [inclusion-minimal material](LINE_DIRECTIONS.md) with
these hypotheses there is consequently a tied inner corner of a
different rotation at such a point, and
$$
                        Y_{02}\le Y_2<H-2/5.                    \tag{1}
$$
This high point is distinct from the threshold at $Y_2=1$.

We show that the second inner transverse forces in a thin strip
above a fixed height exceed what its width permits if all the high
contacts have inward directions. The key scale choice depends on
how far material near the second outer singleton extends in height.

## A first gap with controlled ends

Take the first-row planes of (3) in
[the matching argument](FLAT_MATCHING.md#two-slopes-with-the-same-limiting-ratio),
with scales $R,P$, the larger last crossing $r\ge R$ and $L=r/P$.
We use only the steps through (5) there. They use the two-sided
oscillation and the first-row packet estimate of [the first graph](FLAT_ROW.md),
independently of $b=kD$ or the sign of a top displacement. The two
tilts have opposite signs. We have $L\to0$, and for fixed $J>0$,
$$
 \omega_1(Jr)\le C_J L,\qquad
 \Phi_1(t)\le\gamma_1 t^2/4\quad(r\le |t|\le c_0P),\qquad
 \Psi_1(t)\le C |t| r L\quad(|t|\le c_0P).                       \tag{2}
$$
For the last estimate use the absence of curvature of the low
profile in the gap and the first modulus as in
[the two probes](FLAT_HEIGHTS.md#two-probes-and-a-small-box).

We will use two fixed sign bands. One is at $|t|\asymp P$ on the
sign of the plane with **negative** tilt. Use the displaced strip
of [the matching proof](FLAT_MATCHING.md#enlarging-the-samples-without-losing-the-ratio)
with $w$ of this slope sign, or reflect its horizontal coordinate to
make that slope positive. Choose $\delta$ sufficiently small and
fixed in (7) there. The bound away from zero for the matching ratio
ensures all selected tilts are negative. This gives a strip of first
graph area at least $c r L$ with $\Delta_1\ge c t^2$, in a band
on which the first gap extends by a fixed factor past the used
slopes. This construction requires neither (6) there for the second
modulus nor any end condition. The other band uses $kt>0$ within
$r\ll |t|\ll P$, where $\ll$ in this note denotes a ratio tending
to zero.

Choose $J$ large and fixed, and put
$$
                    B_*=\omega_2(Jr),\qquad \rho=r B_*.
$$
On the first band and on the second up to a small fixed multiple of
$P$ we have
$$
                    \Psi_2(v)\le C |v|\rho .                    \tag{3}
$$
Use [the cut estimate](CURVATURE_CUTS.md) with room to enlarge the
argument by a small fixed factor, using $v=t+O(t^3)$. Its constants
for the two fixed gap endpoints determine $J$. We can extract for
the first band as in the matching proof before choosing $J$.
Use the [common packet law with end control](END_PRESSURE.md).

Whenever $kt>0$, $|t|\asymp S$, $r\ll S\ll P$ and $t_L>0$, the
lower weight comparison in [the first-row argument](FLAT_ROW.md#two-refinements-for-the-height-pairs)
forces the presence of $p_0=(0,0,\alpha_1)$ by taking limits. If
$p_0$ is absent there are no such packets at small scales. In fact
the lower average abscissa is $O(S^2)$, every lower end tends to
height zero, and $x=0$ there determines $z$. As in
[the small end box](FLAT_HEIGHTS.md#two-probes-and-a-small-box),
each minimizing bottom point satisfies
$$
          x_m\le C S|q_1(m)|,\qquad y_m\le C S^2 |q_1(m)|.
$$
This uses only $kt>0$, $|e|+|d|=O(S^2)$ and comparison with $p_0$.
Probing (2) at both signs of a sufficiently large fixed multiple
of $S$ puts the points in a box with sides of orders $SrL,S^2rL,rL$.
Consequently on such a band
$$
                \int t_L\,d\mu\le C S(r L)^2.                  \tag{4}
$$
In particular (4) applies **also** when the second margin is small.
For the other case of [the margin alternative](FLAT_CHARGE.md#a-gap-in-the-possible-margins)
the same bound holds for $\int t_Z\,d\mu$ since $t_Z\asymp t_L$.

## Obtaining more second weight than the strip width

We select packets with $|v|\asymp u\to0$, $\Delta_1\ge c t^2$ and
$\Delta_2\le C\Psi_2(v)$, so that
$$
     Z_*:=\int_{\rm selected}t_Z\,d\mu,\qquad
     \rho=o(Z_*),\qquad \int_{\rm selected}t_L\,d\mu=o(Z_*).   \tag{5}
$$
Take subsequences in the following dichotomy.

If $B_*=O(L)$, take $u=P$ and the negative tilt strip above. Every
contributing packet has $t_L=0$ and has small second margin because
the other alternative requires $d>0$. Its first weight satisfies
$t_X\le CP t_Z$ by [the transverse estimate](FLAT_ROW.md#how-much-weight-can-reach-the-first-outer-graph).
Projection requires first weight at least $c r L$, so
$Z_*\ge c' r L/P$ and (5) follows. One can select just the
contributing packets with a positive first endpoint weight on the
strip at differentiability points.

Suppose now $B_*/L\to\infty$. We work directly on the second
free graph. Put
$$
              u=\sqrt{rP B_*},\qquad r\ll u,\qquad u/B_*\ll P.
$$
The choice allows an arbitrarily large ratio $B_*/L$. There is a
material point with $1-X_2\le J^2 r^2$, $|Y_2-Y_{02}|\asymp B_*$,
since $Jr=o(B_*)$. In signed coordinates $Q=(\operatorname{sign}k)q_2$,
$l=Y_2-Y_{02}$ denote its base by $(Q_*,l_*)$. The two centered
probes give $|Q_*|\le C_J r$. Take samples
$$
       (Q,l)=(\theta Q_*+w,\theta l_*),\qquad
       1/4\le\theta\le1/2,\quad u\le w\le2u .                   \tag{6}
$$
They have area comparable to $uB_*$. At a graph point with realizing
plane $sQ+e l-A_2$, $s=(\operatorname{sign}k)v$, the same
interpolation as in the first strip gives
$$
                  c u^2\le f_2(Q,l)\le C_J r^2+s w .           \tag{7}
$$
For the lower bound $Q\asymp u$ and one can test a fixed small
positive multiple of $Q$ using $A_2+|e|\le C v^2$ at a trace pose
with that slope. Thus $s\ge c'u$, so $kt>0$.

At almost every sample take a realizing plane with an inner equality
by projection. If $s\ge K u$ for $K$ fixed large, then
$A_2\le C s u+C s^2 B_*$, hence $\Delta_2\ge s^2/4$ by increasing
$K$. This gives $|e|\ge c s^2$ by the inner equality and
$\Psi_2(v)=o(v^2)$, before using (3). For $e l_*<0$ use positivity.
For $e l_*\ge0$ subtract the sample from the witness inequality.
These give $s^2 B_*\le C(su+r^2)$ in either case, and
$s\le C u/B_*=o(P)$. Hence all these slopes lie in the first gap.
They require the large second margin alternative by (3). Sum (4)
for their second weights over doubling bands from $Ku$ to $C u/B_*$.
Their projected area is bounded by
$$
                   C(u/B_*)(r L)^2=o(uB_*).                    \tag{8}
$$
The same bound applies to the large second margin alternative on
$c'u\le s<Ku$ by (4). The remaining packets therefore have second
weight $Z_*\ge c''uB_*$. Use (4) again for the lower weight and
$r/u\to0$ to obtain (5). In this case no control of the inverse
height on the second graph was used.

## The sign of the height moment

For the selected packets let $Z_y,L_z,U_z$ be weighted world
differences as in [the moment equations](SWITCH_TORQUE.md). We claim
$$
                        Z_y\ge -C t_L-Cu^2 t_Z.                 \tag{9}
$$
Indeed $Z_y=L_z-U_z$ and $|L_z|\le C t_L$. If $U_z>0$, take a top
witness $m$ and gate point $b'$ in each upper pair. The weak
companion failure gives $1-z_{b'}=O(u^2)$, $q_2(b')=o(u)$ by
[the inner probes](FLAT_ROW.md#how-much-weight-can-reach-the-first-outer-graph).
Using $n_z=(-v,e,1)/\sqrt{1+v^2+e^2}$ and
$|v q_2(m)|\le (1-z_m)/K+o_K(u^2)$ for arbitrarily large fixed $K$
gives
$$
              0<U_z\le C u^2 t_U-c\sum_U w_m(1-z_m).
$$
Thus the mean of $1-z_m$ is $O(u^2)$ and that of $|q_2(m)|$ is
$o(u)$ by the same probes. The current height difference is one.
The first projection of $m-b'$ therefore gives
$U_x=(-kt+o(u))t_U$, as in [the upper weight calculation](FLAT_ROW.md#two-refinements-for-the-height-pairs).
Here $t_L=0$ since a lower weight at this first margin excludes the
upper label. Thus $c u t_U\le|X_y|\le C t_X\le C'u t_Z$, proving
(9). This argument includes packets with $t_X=0$.

Every second outer endpoint tends to the singleton, so
$$
 Z_y=\sum_Z w_{b'}(Y_2(b')-Y_{02})+o(1)t_Z.
$$
Integrate (9) and use (5). For each fixed $\epsilon>0$, at least
$c_\epsilon Z_*$ of the inner weight has $Y_2(b')\ge Y_{02}-\epsilon$
for late indices. Otherwise the integrated average would be bounded
strictly below zero, using bounded heights. The inner equality,
$|e|+\Delta_2\le C u\rho$ and (3) at a slightly larger argument
also give
$$
                  0\le X_2(b')\le C u\rho,\qquad
                         |q_2(b')|\le C\rho .                   \tag{10}
$$

If every line point at height at least $Y_{02}$ had a strictly
inward direction, [the localized field test](HIGH_PRESSURE.md#a-material-test-supported-near-the-line)
would bound the counted weight by $C\rho$ for a fixed small
$\epsilon$. In detail, cover these points by finitely many balls with
uniformly inward directions and take a nonnegative smooth partition
of cutoffs multiplying the directions. The resulting field improves
all active tests weakly and strictly on a smaller cover. Localize it
to $|q_2|,|X_2|\le C'\rho$ with a cutoff one on (10). Its divergence
is $O(1/\rho)$ in volume $O(\rho^2)$. By compactness the counted
points in (10) lie in the smaller cover. The
[vector measure identity](FORCES.md#surface-area-and-force-transmission)
now gives $c'_\epsilon Z_*\le C\rho$, contradicting (5). This proves
the first assertion.

On minimal material [the dependence lemma](LINE_DIRECTIONS.md#locally-required-inequalities-on-an-inner-line)
gives a tie at a different rotation since this point is strictly above
the threshold. The free low contact is on the same axial line in the
direction of increasing physical $y$, because $\kappa_2=0$. Apply
[the shifted end estimate](SIDE_DEPTH.md) with this witness. The
distance to the opposite end is $H-Y_2$, proving (1).

[FlatHigh.lean](FlatHigh.lean) checks the finite strip, scale and
weight comparisons. The selection of packets and the limiting and
geometric arguments are written proofs.

# A height comparison on the two sides of a first gap

Assume hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement),
with $\kappa_1=k\ne0$, $\kappa_2=0$. Use $b=kD>0$ from
[the horizontal row](FLAT_CHARGE.md), and the [inverse heights](HEIGHT_WINDOWS.md)
$L_i$ and moduli $\omega_i$. We work with the original trace and the
[same probability on packets](END_PRESSURE.md) throughout.

**Height comparison.** Suppose $b\ne1$ or there is a point on $y=0$
with $x>0$. Fix $c_0,C_0,C_1>0$ and $0<\beta<1$. Take $P\downarrow0$,
$L=L_1(C_0P)$ and $0<r\le C_1 P L$ such that
$$
  \Phi_1(s)\le\beta\gamma_1s^2\qquad (r\le |s|\le c_0P).       \tag{1}
$$
There is a fixed $\delta>0$ such that for every fixed $A>0$,
$$
              L_2(\delta P)\le C L,\qquad \omega_2(A r)\le C_A L.  \tag{2}
$$
The proof uses both signs of (1) even if the eventual application
uses only one sign of a surface integral.

**End condition.** In particular, if the bottom contains a point
with $x>0$, then
$$
 \min_{y=H} x=\alpha_2,\qquad
 b\ge 1/2\quad\Longrightarrow\quad \max_{y=H} x=\alpha_2 .       \tag{3}
$$
The bottom hypothesis holds automatically for $k>0$ by the
[reversed contact test](FLAT_CHARGE.md#a-bound-with-one-tilt-sign).
For $1/2\le b<1$ with a singleton bottom, the same argument gives
$\max_{y=H}x\le\alpha_2$. It leaves open the possibility of strict
inequality in that case.

## Two probes and a small box

On the two sides of (1),
$$
                   \Psi_1(s)\le C |s| r L\quad (|s|\le c_0P).   \tag{4}
$$
Indeed the integrated low profile has no curvature on the gap.
At a point of its curvature support the [low profile inequalities](SMALL_MARGIN.md#the-two-profiles)
give $W_1\le C B_1=o(s^2)$, impossible by (1). Its right derivative
at $r$ is at most $C r\omega_1(Cr)$ by the
[translation bound](FLAT_PARALLEL.md#the-lower-moment). The
[height inequality](HEIGHT_WINDOWS.md#comparing-opposite-heights-at-a-prescribed-slope)
at $C_0P$ gives $\omega_1(Cr)\le C(L+r/P)\le C'L$. Use convexity,
$B_1(0)=0$ and $\Psi_1\le C B_1$. The same proof works up to a
larger right endpoint on just one sign if (1) extends there.

Consider second graph points with $S\le |v|\le 2S$ and
$\Delta_2\ge\eta v^2$, for fixed $\eta>0$. In the range
$$
                     K r\le S\le cP                              \tag{5}
$$
for fixed sufficiently large $K$ and small $c$, every contributing
packet has $\Delta_1\ge c' t^2$, by (1) and $v=t+O(t^3)$. Thus the
[second alternative](FLAT_CHARGE.md#a-gap-in-the-possible-margins)
is necessary. In particular the bottom corner $p_0=(0,0,\alpha_1)$
must minimize $ktx$ at the bottom, and $t_Z\asymp t_L$,
$t_X\le CS^2 t_L$. Here $t_L$ denotes lower contact weight, unrelated
to the inverse height $L$.

If the bottom has a point with $x>0$, only $kt>0$ is possible.
At every bottom endpoint $m$ the comparison to $p_0$ in
[the end boxes](FLAT_ENDS.md#boxes-at-the-ends) gives
$$
           x_m\le C_2 S|q_1(m)|,\qquad y_m\le C_2 S^2|q_1(m)|.
$$
Probe (4) at $\pm 2C_2 S$, making $c$ small after fixing $C_2$.
We obtain $2C_2 S|q_1(m)|\le x_m+C S r L$. The endpoints are in a
box about $p_0$ with sides of order $S r L,S^2r L,r L$. Thus
$$
   \int(t_L+t_Z)\,d\mu\le C S(r L)^2,\qquad
   \int t_X\,d\mu\le C S^3(r L)^2 .                             \tag{6}
$$
These integrals count just the indicated packets. The box estimate
applies to individual endpoints and the integral of $t_Z$ bounds
the [projected area on the second graph](HEIGHT_CHARGE.md#how-much-area-the-other-row-can-supply)
up to a constant. For a fixed sign $kt>0$, (6) uses no other point
on the bottom.

## Below the gap

For any fixed $C_3,\eta>0$, at $0<T\le C_3r$ the second graph area
at $T\le |v|\le 2T$, $\Delta_2\ge\eta v^2$ is at most
$$
                              C T L.                             \tag{7}
$$
If the bottom contains a point with positive abscissa, use the
[direct area estimate](FLAT_ENDS.md#two-direct-applications)
$CT^2\omega_1(C T)$, with $\omega_1(CT)\le C L$. This also handles
$kt>0$ in all cases. For the remaining sign and singleton bottom
we give the modification to the [signed integral](FLAT_ENDS.md#the-sign-selecting-the-whole-bottom).
With its cutoff in the first slope and its notation,
$$
 Z_*\le C L_*+CT^5,\qquad
 \int\chi\sum_L w x_m\,d\mu\le C(T^2 W^2+T L_*),\qquad
                       W=\omega_1(C_4T)\le C L.
$$
Here $L_*, Z_*$ are the cutoff integrals of the corresponding
weights. Keep these inequalities before using the power bound on
the bottom box. Below $x_m\le J T$ for fixed large $J$, probe (4)
at $\pm c_0 P$ to get $|q_1(m)|\le C_J(T/P+r L)\le C'_J L$.
Comparison to $p_0$ gives $y_m\le C_J T^2$ as in that proof.
The box has sides $O_J(T),O_J(T^2),O_J(L)$, so its endpoint mass
is at most $C_J T L$, since $T\le C P L$. Above the cutoff divide
the moment integral by $J T$. This yields
$$
               L_*\le C_J T L+(C/J)(T W^2+L_*).
$$
Absorb the last term by fixing $J$ large. The same bound follows
for $Z_*$ and hence for the projected area. This proves (7) without
assuming a lower bound on $T/r$.

## A rectangle using the last small slope

Choose $K_0$ large and fixed, and put $B=L_2(K_0r)$. We show
$B\le C L$. Suppose instead $B/L\to\infty$ on a subsequence.
On a side realizing $B$ write $l$ for positive height displacement,
reflecting the tilt with it. Write $q=q_2$ and $f=f_2$.

In a small closed base box use the closure of the data at second
graph differentiability points with a realizing inner equality
from the packet law. This is a full area set before restricting
slopes, by projection. Retain the base point, the slope, tilt and
intercept, and use the compact local patch. Take a constant $a>0$
small, with $a< (1-b)/2$ when $b<1$. Let $T$ be the maximum of
$|v|$ in these closed data subject to
$$
        |v|\le K_1 r,\qquad \Delta_2\ge 3v^2/8,\qquad |q|\le a |v| . \tag{8}
$$
Here $K_1$ is sufficiently large after $K_0$, also larger than
$2K$ in (5). For almost every height $0<l<B$ the axis derivative
is $p(l)^2\le (K_0r)^2$. Pass to the axis from full area points.
The vertical derivative fixes the limiting tilt and an inner
equality persists. As in [the axis estimate](FLAT_CUTS.md#both-height-signs-when-the-product-is-below-one),
$A_2\le l p(l)^2$, $|v|\asymp p(l)>0$ and $\Delta_2\sim v^2/2$.
Thus these data qualify in (8). In particular $T>0$, and integration
up to $B$ gives
$$
        f(0,B)\le C T^2 B,\qquad T/B\le K_1r/B=o(P).               \tag{9}
$$
The small right side in the first inequality matters if $T\ll r$.

Use the maximizing plane, of signed slope $\tau T$. With $\gamma=1/2$
take the rectangle
$$
          3/2\le \tau q/(\gamma T)\le5/2,\qquad B/4\le l\le B/2.
$$
It has area $\gamma T B/4$. The [full height calculation](HEIGHT_CHARGE.md#a-rectangle-of-full-height-order)
through its inequality (9) applies. Indeed the plane from (8) has
$A_2\le(1/4+o(1))\gamma T^2$ and its tilt term is $o(T^2)$.
Almost every point has a realizing plane with an inner equality and
$\Delta_2\ge\gamma T^2/6$. For $|v|\ge J_0T$, where $J_0\ge16$ is
fixed large enough, the same calculation gives
$$
       \Delta_2\ge3v^2/8,\qquad |q|\le a|v|,\qquad
                   c' v^2 B\le C T|v|+C T^2 B.                 \tag{10}
$$
For the last inequality the tilt has magnitude at least $c' v^2$.
For negative tilt use positivity of $f$, and for positive tilt
test at $(0,B)$ using (9). Thus $|v|\le C T/B=o(P)$. Also $|v|>K_1r$
by the maximality in (8).

If $b<1$, such large slopes in (10) contradict the
[pointwise limit](FLAT_CUTS.md) since $|q/v|\le a<1-b$.
For $b>1$ the second alternative is impossible. If $b=1$, the
bottom hypothesis is in force. Sum (6) over dyadic bands covering
$K_1r< |v|\le C T/B$ to get area at most $C(T/B)(r L)^2=o(T B)$.
All those bands lie in (5), enlarging $K_1$ if necessary.
At the remaining points $\Delta_2\ge\gamma T^2/6$ and $|v|<J_0T$.
Since $\Delta_2\le C v^2$, finitely many bands in (7) bound their
area by $C T L=o(T B)$. This contradicts the area of the rectangle.

For $b\ne1$ the [skipped axis scales](FLAT_CUTS.md#both-height-signs-when-the-product-is-below-one)
(and [the case above one](FLAT_CHARGE.md#skipped-slopes-on-the-height-axis))
give $L_2(\delta P)=B$ for $K_0$ large and $\delta$ small.
For $b=1$, a dyadic range $S/2<p_{2,\pm}\le S$ inside
$K_0r<p_{2,\pm}\le\delta P$ of length $w$ supplies area at least
$c' S w^2$ at $|v|\asymp S$, $\Delta_2\ge v^2/4$ by the
[short interval argument](HEIGHT_WINDOWS.md#short-intervals-of-the-height-variable).
Truncate the last range at $K_0r$ if needed. Choose $K_0,\delta$
so these bands fit in (5) with room. Equation (6) gives $w\le C r L$.
The sum is at most $C(1+\log(P/r))r L=o(L)$. This proves the first
part of (2). For the second use the height inequality at $\delta P$
and $r/P\le C_1 L$.

## Testing the top of the tube

For $b>1$ use [the bottom extremum](FLAT_EXTREME.md). Take $b<1$
or take $b=1$ with a bottom point of positive abscissa. We now
construct (1) using only the first row. Take the
[paired patches](FLAT_ROW.md#paired-patches) of scale $P$ and
witness height magnitude $L_0$. For each sign $\sigma$ choose a
plane with $\sigma t\asymp P$ and $A_1\le C P^2 L_0$. Set
$L=L_1(C_0P)$ with $C_0$ large as in the
[first witness observation](FLAT_FLUX.md#from-a-single-slope-sign-to-a-gap-on-both-signs).
In particular $L_0\le 2L$. Let $r_\sigma$ be the last crossing of
$\Phi_1(\sigma s)=\gamma_1s^2/4$ below the chosen slope. It exists
and $r_\sigma=o(P)$ by oscillation and monotonicity.

On **each** sign $r_\sigma\le C P L$. Otherwise the chosen plane
has $A_1=o(P r_\sigma)$ along a subsequence. Testing it at a
[crossing witness](NO_ISOLATED_PAIR.md#a-forced-patch-of-surface)
forces a height displacement $l'\ge c' r_\sigma/P$ in magnitude.
At that point $|q_1|\le C r_\sigma$ and $1-X_1\le C r_\sigma^2$.
The same witness observation with $z=r_\sigma$ gives $L\ge l'/2$,
a contradiction. Fix $C_0$ for these two tests before choosing any
further rectangles. With $r=\max r_\sigma$ we have (1) at $\beta=1/4$
and fixed small $c_0$. In particular (2) and (4) now apply.

Suppose $\Lambda_\sigma=\max_{y=H}\sigma k(x-\alpha_2)>0$.
Use the [first graph rectangle](FLAT_FLUX.md#from-a-single-slope-sign-to-a-gap-on-both-signs)
for this sign with $L=L_1(C_0P)$, on the height side realizing $L$.
It has area $\ge c' P L^2$. Almost everywhere the slope belongs to
$a_1 P\le \sigma t\le a_2 P$ and $A_1\le C L t^2$. On this sign (1)
extends past the occupied slopes by a fixed multiple of $P$,
by monotonicity and the local Lipschitz bound of order $P$. More
precisely one can pass to a limit of the supremum of the occupied
slopes divided by $P$ and take $a_2$ just above that limit. The
chosen patch and these slopes have the same last crossing. Thus
(4) holds up to $a_2P$ on this sign. On the other sign it still
holds up to $c_0P$.

In the first alternative of the margin estimate, the
[signed flux bound](FLAT_FLUX.md#integrating-the-second-transverse-moment)
counts at most
$$
      C P r\omega_2(C_*r)\omega_2(C'P)\le C P r L\omega_2(C'P)
                             =o(P L^2)                           \tag{11}
$$
of first transverse weight. This uses (2). The band can be enlarged
slightly for $v=t+O(t^3)$. In the second alternative with $kt<0$
the bottom can have no point with $x>0$, since the corner has to
minimize $ktx$. Thus if there is such a point, $\Lambda_\sigma>0$
is impossible for $\sigma k<0$ by projection of (11). This gives
$\min_{y=H}x\ge\alpha_2$. The reverse inequality is the
[singleton height test](SINGLE_OUTER.md).

Take instead $kt>0$ and $1/2\le b\le1$. On the second alternative,
$$
    0<c'\le \frac{e}{kt^2}\le \frac{1}{2b}+o(1)\le1+o(1).
$$
Indeed $\Delta_2\ge c' t^2$, $ke>0$ and an inner equality gives
$|e|\ge c'' t^2$. The full second row gives
$eD\le\Delta_2\le(1/2+o(1))t^2$. At the minimizing bottom witness
write $q=q_1(m)$ and compare heights to the corner $p_0$. In the
notation of the [end comparison](FLAT_ENDS.md#boxes-at-the-ends),
$$
 x_m+\lambda t q+\frac{(n_y)_y+k(n_y)_z}{(n_y)_x}y_m\le0,
 \qquad \lambda=\frac{(n_y)_z}{t(n_y)_x}
                 =1-\frac{e}{kt^2}+O(P).                       \tag{12}
$$
The coefficient of $y_m$ is positive and of order $1/P$. Thus
$-o(1)\le\lambda\le1-c_3$ for some $c_3>0$.
For $tq\le0$, use (4) at $t$ to get
$|tq|\le x_m+C|t|r L$. Since $x_m\le(1-c_3)|tq|$, this gives
$|q|\le C r L$. For $tq>0$ one has $x_m\le o(P)|q|$, so use
(4) at $-\sigma c_0P$ to get the same bound. These two tests
avoid assuming a long extension of the opposite gap. From (12),
$x_m\le CP r L$ and $y_m\le C P^2r L$. The box argument of (6)
now gives first transverse weight at most $C P^3(r L)^2=o(P L^2)$.
Together with (11) this contradicts the lower bound for the rectangle,
by projection on the first free graph. This proves $\max_{y=H}x\le\alpha_2$, including
$b=1/2$. When a bottom point has $x>0$, the minimum already equals
$\alpha_2$, which proves (3).

[FlatHeights.lean](FlatHeights.lean) checks the finite inequalities
for the two probe scales, the end boxes, the height comparison,
the signed coefficient and the final area contradiction. The support,
measure and limiting arguments are written proofs.

# Material crossing at the entrance to a wing

At a high-ratio full-slab interval, a positive volume occupies the remaining wing at every time. To retain the same material over that interval, one can bound the material that could cross the opening. The estimate uses fixed material points and does not require a bound on the change of the horizontal supports. [Wing-mass bound](BRIDGE_ROLL.md#a-positive-wing-depth-along-the-short-transition)

## A translation-independent test

Let $g_t(p)=R_tp+d_t=(x_t(p),y_t(p),z_t(p))$ carry a body $B$ in $K_4$ on a closed interval $I$. Suppose material point $p$ is in the lower wing $x_t(p)<0$ at one time and has $x_t(p)\ge0$ at another. At some intervening time,

$$
x_t(p)=0,\qquad 0\le y_t(p)\le1 .
$$

Indeed the continuous function $-x_t(p)-\max(y_t(p)-1,0)$ is positive in the wing and nonpositive outside it. At a zero, $-x_t(p)$ is nonnegative and equals $\max(y_t(p)-1,0)$. The wall alternative $x_t(p)\ge0$ or $y_t(p)\le1$ forces $x_t(p)=0$ and $y_t(p)\le1$. The lower outer wall bounds $y_t(p)$ below. The argument holds in either order and when an upper wing is present.

Keep any fixed $a,b\in B$. At the crossing, $x_t(b)\le1$ and $y_t(a)\ge0$ imply

$$
\big(R_t(b-p)\big)_x\le1,\qquad \big(R_t(p-a)\big)_y\le1. \tag{1}
$$

Let $\mathcal R$ be a compact set containing all the orientations on $I$. In a compact material domain $Q_0$ containing $B$, define

$$
\mathcal A_-=\{p\in Q_0:\ \exists R\in\mathcal R,\
                     (R(b-p))_x\le1,\ (R(p-a))_y\le1\}.
$$

All material outside $\mathcal A_-$ has constant lower-wing membership throughout $I$. With several fixed anchors, impose (1) for all choices of $a,b$ at the **same** orientation inside the existential test. The upper-wing test, from the corridor reversal $(x,y,z)\mapsto(1-z,6-y,1-x)$, uses $(R(p-b))_z\le1$ and $(R(a-p))_y\le1$. Its aperture is at $z=1,\ 5\le y\le6$.

Let $S$ be a measurable bounded common material mask at the two endpoint poses, and $W_0,W_1$ their preimages of $x<0$. The set

$$
D_-=\big(S\cap(W_0\mathbin{\triangle}W_1)\big)\setminus\mathcal A_-
$$

is absent from $B$, so $ |B|\le |S|-|D_-|$. If both wing tests are used, subtract the measure of the union of the two excluded sets. With $W_0$ from any reference time in $I$, the material portion $E=B\cap (W_0\setminus\mathcal A_-)$ remains in that wing on the entire interval, and

$$
|E|\ge |B\cap W_0|-|S\cap W_0\cap\mathcal A_-|.
$$

Thus the cost in the common-wing mass estimate is a volume in the admissible masks. It can be used alongside the earlier estimate by diameter times angular change. For a finite cover of $\mathcal R$, it is enough on each orientation box to lower-bound at least one displacement in (1) above one. The choice of displacement may depend on the box. [Earlier fixed-wing estimate](BRIDGE_ROLL.md#a-fixed-portion-of-the-wing-through-a-short-rotation) · [Lean crossing and displacement theorems](WingAperture.lean)

## Form on the material lines

Write $p=(s,v)$ for a point on the material line at transverse coordinate $v$, $a=(s_a,v_a)$, $b=(s_b,v_b)$. Let $u=w_x>0$ and $k=w_y>0$. Write $r_x,r_y$ for the transverse parts of the corresponding rotation rows. The two inequalities (1) hold exactly on the possibly empty interval

$$
L^*(R,v)=s_b+\frac{r_x\cdot(v_b-v)-1}{u}
\ \le\ s\ \le\
F^*(R,v)=s_a+\frac{1-r_y\cdot(v-v_a)}{k}.
$$

On a line, $\mathcal A_-$ is therefore the union of these intervals over the admissible rotations. Its existence test uses only two affine functions of $v$ for each rotation.

There is an additional conclusion when $F^*(R,v)<L^*(R,v)$ for every rotation on the arc. Let $F_t(v)$ be the actual station of $y=1$ and $L_t(v)$ that of $x=0$. The bounds $y_t(a)\ge0$ and $x_t(b)\le1$ give $F_t(v)\le F^*(R_t,v)<L^*(R_t,v)\le L_t(v)$. Each open interval $(F_t,L_t)$ is empty of material. Their union is the entire open interval $(\min_I F_t,\max_I L_t)$. For a station lying strictly between the two extrema, either it lies in one of the intervals achieving an extremum, or the continuous midpoint $(F_t+L_t)/2$ passes through it between those times. This cuts out the space between the measured endpoint gaps even when the two endpoint gaps are disjoint. The comparison of $F^*,L^*$ is independent of every translation along the arc. [Earlier absolute material-line bounds](BRIDGE_ROLL.md#an-absolute-comparison-using-the-gap-at-the-lower-wall) · [Lean interval and sweep theorems](WingAperture.lean)

## Transporting a fixed outer support

Let $b$ attain $x_{t_0}(b)=1$ at a reference pose in the horizontally normalized motion. Keep this material point and set $\alpha_t=r_x(t)/u_t$. At every other pose $x_t(b)\le1$, so the actual lower-wing threshold satisfies

$$
L_t(v)-L_{t_0}(v)\ \ge\
 \frac1{u_{t_0}}-\frac1{u_t}
 +(\alpha_t-\alpha_{t_0})\cdot(v_b-v). \tag{2}
$$

Indeed $L_t(v)=s_b-x_t(b)/u_t+\alpha_t\cdot(v_b-v)$, with $x_{t_0}(b)=1$. Thus any material initially in a line's wing stays there if its station is below $L_{t_0}(v)$ by more than the supremum of the negative part of the right side of (2). Integrating the per-line loss bounds the lost volume. One can cap each summand by the available wing length in the known masks. This comparison uses the transverse position of one support, the signed change of the reciprocal advance, and the same material line throughout.

There is a direction on which no margin is needed. Assume the material normal of the full world $z$ slab stays fixed as $(p,\kappa n)$ with $\kappa=\sqrt{1-p^2}$, and keep the orientation of the transverse perpendicular $f$ for which $r_x=-upn/\kappa+kf/\kappa$. Write $r(t)=k_t/u_t$, so

$$
\alpha_t=-pn/\kappa+r(t)f/\kappa,\qquad
1/u_t=\sqrt{1+r(t)^2}/\kappa.
$$

If $u_t\ge u_{t_0}>0$ and $k_t\ge k_*>0$ throughout the interval, then every transverse location with $f\cdot(v_b-v)\le k_*/\kappa$ has $L_t(v)\ge L_{t_0}(v)$. In fact $r(t)\le r(t_0)$. The secant slope of $r\mapsto\sqrt{1+r^2}$ between them is at least its derivative $r(t)/\sqrt{1+r(t)^2}=k_t/\kappa$. Substitute into (2). All material initially in the lower wing on those lines therefore remains there, with no upper bound on the net rotation required. The same proof allows backtracking within $u_t\ge u_{t_0}$.

For example, take $f=(-21,20)/29$, $Q=[-1/2,1/2]^2$, and $k_*/\kappa=9/10$. Without specifying $v_b$, the protected lines include $f\cdot v\ge41/58-9/10$. Its complement in $Q$ is a corner triangle with area $(41/29-9/10)^2/(2(21/29)(20/29))=22201/84000$. Hence the guaranteed portion of the transverse square has area $61799/84000$. To bound material rather than transverse area, use the actual available wing intervals on the complement. [Secant inequality in Lean](WingAperture.lean)

### A varying slab normal

Allow the projected slab normal $n_t$ and its pitch $p_t$ to change. Keep $u_t,k_t>0$ and take $f_t$ as the same directed quarter-turn of $n_t$. Write $r_t=k_t/u_t$, $P_0=4/25$, and $\kappa_*=987/1000$. Suppose that on the whole interval

$$
0<r_t\le r_{t_0}\le4,\qquad k_t/\kappa_t\ge43/50,\qquad
|p_t|\le P_0,\qquad
|p_t-p_{t_0}|\le\epsilon_p,\qquad
\|n_t-n_{t_0}\|_2\le\epsilon_n .
$$

Apply (2) first with $p,n$ fixed at the reference values and with the actual ratio $r_t$. The secant comparison makes the resulting right side nonnegative wherever $f_{t_0}\cdot(v_b-v)\le43/50$. To restore the actual $p_t,n_t$, use

$$
\left|\frac1{\kappa_t}-\frac1{\kappa_{t_0}}\right|
\le \frac{P_0\epsilon_p}{\kappa_*^3},\qquad
\left|\frac{p_t}{\kappa_t}-\frac{p_{t_0}}{\kappa_{t_0}}\right|
\le\frac{\epsilon_p}{\kappa_*^3}.
$$

These follow by differentiating $(1-p^2)^{-1/2}$ and $p(1-p^2)^{-1/2}$ in the stated pitch range. The change in $1/u=\sqrt{1+r_t^2}/\kappa_t$ costs at most $\sqrt{17}P_0\epsilon_p/\kappa_*^3$. For $\alpha=-pn/\kappa+r_t f/\kappa$ the change in its dot product with $v_b-v$ costs at most

$$
\sqrt2\left(\frac{(1+4P_0)\epsilon_p}{\kappa_*^3}
            +\frac{(P_0+4)\epsilon_n}{\kappa_*}\right).
$$

Here $\|v_b-v\|_2\le\sqrt2$, and the directed quarter-turn preserves the norm of $n_t-n_{t_0}$. The rational coefficients $16/5$ and $6$ dominate the two resulting coefficients of $\epsilon_p,\epsilon_n$. It follows that $L_t(v)\ge L_{t_0}(v)-(16/5)\epsilon_p-6\epsilon_n$ on those lines, independently of the change in $r_t$.

For a high-ratio full $z$ slab of a body of volume greater than $58/25$, the initial lower wing has volume greater than $1/50$. If $f_{t_0}\cdot v_b\le0$ in the centered material square, then every material line meets the transverse criterion because $\|f_{t_0}\|_1/2\le1/\sqrt2<43/50$. Under $\epsilon_p,\epsilon_n\le1/1000$, a fixed portion of the wing of volume **greater than $27/2500$** remains there over the entire interval. Indeed at most $ (16/5+6)/1000=23/2500$ in volume can be within the discarded distance of the initial threshold, since the square has area one. The hypotheses concern the containing slab normal, the outer support, and a one-sided bound on the advance ratio. The companion normal can undergo a much larger rotation than in a diameter-times-angular-change estimate. Without the bound on $v_b$, restrict the conclusion to the transverse region where the criterion holds and use its initial wing mass. [Wing floor](BRIDGE_ROLL.md#a-positive-wing-depth-along-the-short-transition) · [Rational margins in Lean](WingAperture.lean)

### Counting the same material at several times

Let $S_v$ be an outward common material mask on line $v$, after imposing any swept-gap and aperture exclusions. Suppose the occupied length has a cap $L(v)$. At chosen times $t_i$ with $u_i>0$ the virtual lower wing on this line is $W_i=S_v\cap(-\infty,L_{t_i}(v))$. Write $A_i(v)=|W_i|$ and let the observed lower-wing mass be $m_i$. For nonnegative weights $\eta_i$,

$$
V+\sum_i\eta_i m_i
\le \int_Q\left[C(v)+\sum_i\eta_i\min(C(v),A_i(v))\right]\,dv,
\qquad C(v)=\min(L(v),|S_v|).
$$

The bounds on each counted length hold simultaneously. The sets $W_i$ are nested on a fixed line since they are cuts of the same mask by lower half-lines. The displayed expression is the exact maximum on that line with these constraints: take the earliest $C(v)$ of allowed material in $S_v$. A measurable threshold with that length exists by the continuity of length as the cut moves. This prefix intersects each $W_i$ in length $\min(C(v),A_i(v))$. Additional occupied-span restrictions from the full paired-yaw envelope can reduce the line maximum.

At several high-ratio full-slab poses every counted mass satisfies $m_i\ge V-23/10$, giving a common upper bound for $(1+\sum_i\eta_i)V$. One can also count the part of the body that remains in the wing throughout an arc. Its virtual mask is the intersection of the relevant half-lines with $S_v$, so it is another lower cut. A lower bound for any persistent subset from (2) or the aperture estimate is a lower bound for the whole counted part. This formulation lets the normalized placement invariant constrain all the station cutoffs before the weighted integral. [Common invariant and volume capacity](BRIDGE_ROLL.md#a-direct-volume-condition-on-the-placement-invariant)

## Upper-wing material at a zero of the pitch

Suppose $V>23198586244/10^{10}$ and the body earlier fit a full $z$ slab of material normal $(p_0,\kappa_0 n_0)$. At a later pose suppose the material $z$ pitch is zero and the projected direction $n$ has ratio at least $4/5$. The normalized unit $z$ slab at that pose omits only the upper wing. The zero-pitch upper bound $23078586244/10^{10}$ on the part in this slab gives upper-wing mass $m>3/250$. Every point of that wing crosses the upper aperture between the two poses. If $S_1$ is an outward final material mask and $W_+^1$ is the final upper-wing region, this implies

$$
|S_1\cap W_+^1\cap\mathcal A_+|>3/250 .
$$

The same condition applies at a zero of a continuous high-ratio pitch sign change after the full-slab pose. It rejects a rotation domain when too little of the final upper-wing mask can reach the aperture anywhere in the domain. [Zero-pitch subset bound](BRIDGE_ROLL.md#a-common-pitch-sign-across-an-entire-high-ratio-sector)

In the case $1/20\le p_0\le4/25$ there is also a missing region in the whole zero-pitch pose. Take $u=w_x\ge0$, $k=w_y\ge43/50$, and let $\lambda=p_0/\kappa_0$, where $\kappa_0=\sqrt{1-p_0^2}$. Put $\epsilon=\|n_0-n\|_2$. At zero pitch, for two material points $a,q$ the longitudinal difference is $s_q-s_a=u(x_q-x_a)+k(y_q-y_a)$ and $n\cdot(v_q-v_a)=z_q-z_a$. The earlier unit slab gives

$$
z_q-z_a+\lambda \big(u(x_q-x_a)+k(y_q-y_a)\big)
\ \le\ 1/\kappa_0+\sqrt2\,\epsilon .
$$

The error uses the original unit transverse square for the same two points. This bound applies to every point $a$ in the body and every $q$ in the upper wing. Let $G$ be the supremum on the upper wing of $(z_q-1)+\lambda k(y_q-5)+\lambda u x_q$. The three summands are nonnegative. The definition of $G$ confines the projection onto $(z_q-1,y_q-5)$ to a triangle of area $G^2/(2\lambda k)$, and the unused $x_q$ interval has length at most one. Thus $G\ge\sqrt{2\lambda k m}$, and the earlier slab excludes the entire region below the affine lower bound

$$
z_a\ \ge\
\lambda\left(k(5-y_a)-u x_a-\frac{p_0}{1+\kappa_0}\right)+G-\sqrt2\,\epsilon . \tag{3}
$$

For $u>0$, keeping all three deficits gives the further bound $G^3\ge6\lambda^2ku\,m$ by the octant tetrahedron. Both moment bounds refer to the same $G$.

If $\epsilon\le1/1000$, then $1/20\le\lambda<163/1000$, $p_0/(1+\kappa_0)<81/1000$, $u<511/1000$, and $G>32/1000$. The height and norm assumptions give the bound on $u$, and the mass floor gives $2\lambda k m>2(1/20)(43/50)(3/250)>(32/1000)^2$. Equation (3) forces $z_a>43/500$ for $y_a\le3$, and $z_a>99/500$ throughout the lower wing. For $y_a\le9/2$, the bracket in (3) is at least $-162/1000$, so $z_a>4/1000$ even there. In particular a normalized $z=0$ support must have $y>9/2$ at this zero-pitch pose. These bounds use both the earlier containing slab and the positive mass in the new upper wing. They constrain absolute placements independently of the motion between the two poses. [Rational margins in Lean](WingAperture.lean)

If $0\le u\le11/25$, every such $z=0$ support in fact has $y>251/50$. For $y\le251/50$, use $k\le1$ and $x\le1$ in (3) to get

$$
z_a\ge G-\lambda(u+101/1000)-1415/10^6 .
$$

If $u\le1/5$, use the square-root bound for $G$ and replace $u$ in the subtracted term by $1/5$. The resulting comparison is concave in $\lambda$, and squaring at the two endpoints gives a strictly positive lower bound. For $1/5\le u\le11/25$, use the cube-root bound. The comparison is concave separately in $\lambda$ and in $u$, so it is bounded below by the smallest value at the four pairs of endpoints. Cubing proves strict positivity there.

Take this $z=0$ support and the lower wall witness with $x=0,\ y\le1,\ z\in[0,1]$. Their height difference exceeds four. Their horizontal midpoint lies in $[0,1/2]^2$ in the $xz$ coordinates. The same long-chord ellipsoid comparison for the two-wall missing box, reflected in $z=1/2$, now excludes

$$
[17/100,33/100]\ \times\ [279/100,321/100]\ \times\ [17/100,33/100].
$$

The reflection applies to the ellipsoid inclusion for this pair. That inclusion depends on its length, height separation and midpoint, and works for either sign of the horizontal chord direction. The original box from the upper wall witness remains available and the two boxes are disjoint. [Long-chord exclusion](CHORD_YAW.md) · [Fixed box comparison](BRIDGE_ROLL.md#a-fixed-missing-region-from-the-two-wall-supports) · [Six endpoint comparisons in Lean](WingAperture.lean)

The extra chord also works for the smaller earlier slopes $1/2000\le\lambda\le1/20$. Use the sharper penalty $\lambda p_0/(1+\kappa_0)\le\lambda^2/2$ in (3). For $y\le203/40$ and every $0\le u<511/1000$ the right side is at least

$$
\sqrt{2\lambda(43/50)(3/250)}-(586/1000)\lambda-\lambda^2/2-1415/10^6 .
$$

This concave expression is positive at both endpoints, by exact squaring. Hence every $z=0$ support has $y>203/40$ in this small-slope regime. At volume above $58/25$ the earlier high-ratio compatible-slab lower bound supplies $|p_0|>1/2000$. Combining these cases gives the reflected box for every positive earlier pitch in that high-ratio sector with $\|n_0-n\|_2\le1/1000$ and current $u\le11/25$. The current exact volume cover uses the larger-slope case. [Compatible-pitch lower bound](BRIDGE_ROLL.md#a-common-pitch-sign-across-an-entire-high-ratio-sector) · [Exact endpoint comparisons in Lean](WingAperture.lean)

### Using the clipped heights in the exact cover

Assume that the current pose has both strict wings, so the two ordered wall witnesses are available. On an orientation box write $u\in[u_-,u_+]$ and $k\in[k_-,k_+]$. For $x\le1$, the right side of (3) is at least

$$
\lambda\big(k(5-y)-(u_++81/1000)\big)
+\big((9/125)u_-k_-\lambda^2\big)^{1/3}-1415/10^6.
$$

This is concave in $\lambda$, so its minimum is at one of $a=1/20,\ b=163/1000$. For the lower wing or its wall point at $x=0$, the lateral allowance improves from $u_++81/1000$ to $81/1000$. There the expression increases with $\lambda$ because $y\le1$.

At zero pitch the world $z$ coordinate is constant along each material line. For an upper enclosure $z_+$ on a transverse cell, invert both endpoint lower bounds to obtain the necessary minimum world height. For coefficient $\lambda$ and lateral allowance $c$, this is

$$
5-H_\lambda/k_{\mathrm{bound}},\qquad
H_\lambda=c+(z_+-g_\lambda)/\lambda,\qquad
g_\lambda=\big((9/125)u_-k_-\lambda^2\big)^{1/3}-1415/10^6 .
$$

Use $k_{\mathrm{bound}}=k_-$ when the upper enclosure for $H_\lambda$ is nonnegative and $k_+$ otherwise. For the core, take the smaller of the two height bounds. For the lower wing also apply the bound at coefficient $a$ with its smaller lateral allowance. Round $g_\lambda$ down by integer cube-root comparison and round the inverted heights down. Evaluate the same core height bound at $z_+=0$ to localize the attained support at $z=0$. At the lower wall witness use $z\ge a(4k_- -81/1000)+g_a$. These two conditions strengthen the placement strips. The paired-yaw length cap and the two-wall missing box apply on the same transverse cells. [Ordered wall witnesses](BRIDGE_ROLL.md#an-ordered-wall-chord-at-the-boundary) · [Absolute interval integration](BRIDGE_ROLL.md#an-absolute-comparison-using-the-gap-at-the-lower-wall) · [Fixed missing box](BRIDGE_ROLL.md#a-fixed-missing-region-from-the-two-wall-supports) · [Concavity and inversion in Lean](WingAperture.lean)

The cover also keeps the actual relation $kx=u(y-1-\tau(v))$ on the line. At zero pitch $u^2+k^2=1$ and the penalty in (3) is $\lambda p_0/(1+\kappa_0)=\lambda^2\kappa_0/(1+\kappa_0)\le\lambda^2/2$. Substitution gives the additional lower height

$$
y\ \ge\ 5+u^2(\tau(v)-4)
+k\min_{\lambda\in\{a,b\}}\frac{g_\lambda-\lambda^2/2-z_+}{\lambda}. \tag{4}
$$

In fact $g_\lambda-\lambda^2/2-z_+$ is concave as a function of $\lambda$ before rounding. Its quotient by the positive affine denominator $\lambda$ is bounded below by the smaller endpoint quotient. This follows by comparing the concave numerator to the chord between the endpoints, each of which is at least the same endpoint minimum times its denominator. The integer comparison rounds the penalty up and the quotient down. Equation (4) uses the current line crossing and applies alongside the two bounds already used.

The two covers with $u\ge21/50$, $k\ge43/50$, zero current pitch and projected ratio at least $4/5$ visit 80 and 76 orientation boxes and 3,140 and 2,970 placement boxes. They give caps $2319909/10^6$ and $2319986/10^6$, respectively. Thus **a passage satisfying the earlier-slab and strict two-wing hypotheses at such a pose has $V\le2319909/10^6$**. For $V\le23198586244/10^{10}$ the claim is immediate. Above that threshold the wing-mass cut and all of the earlier paired-yaw constraints apply. The two exact partitions bound every supported placement and do not require a prescribed marked transverse direction. The code also subtracts the reflected missing box where its hypotheses hold.

Both comparisons extend to $u\ge2/5$ with cap $2319999/10^6$. The primary visits 2,738 orientation boxes and 143,233 placement boxes. The alternate visits 2,624 and 137,077.

~~~sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/one_slab_gap.cpp -o /tmp/sofa-zero-pitch-wing
/tmp/sofa-zero-pitch-wing --zero-pitch-wing --min-advance 420000 --wall-box
/tmp/sofa-zero-pitch-wing --zero-pitch-wing --min-advance 420000 --wall-box --alternate
/tmp/sofa-zero-pitch-wing --zero-pitch-wing --min-advance 400000 --wall-box
/tmp/sofa-zero-pitch-wing --zero-pitch-wing --min-advance 400000 --wall-box --alternate
~~~

### A signed current pitch

There is an analogous height inequality if the current $z$ pitch is $p$ instead of zero. Let $\kappa=\sqrt{1-p^2}$, assume $u,k>0$, and write

$$
C=\kappa_0\kappa+p_0p>0,\qquad \lambda=(p_0-\kappa_0p/\kappa)/C>0,\qquad
E=(\kappa_0/C)\sqrt2\,\|n_0-n\|_2 .
$$

The earlier material normal is $\frac{\kappa_0}{\kappa}(p,\kappa n)+(p_0-\kappa_0p/\kappa)e_s+(0,\kappa_0(n_0-n))$, where $e_s$ is the material longitudinal unit direction. At the current pose apply the earlier slab inequality to the displacement from any point $a$ to an upper-wing point $q$. Its world $z$ coefficient from the first two terms is $C$. The penalty after dividing by $C$ satisfies $1/C-1=\lambda^2\kappa^2 C/(1+C)\le\lambda^2/2$. The same upper-wing maximum $G$ then yields

$$
z_a\ \ge\ \lambda(k(5-y_a)-u x_a)+G-\lambda^2/2-E .
$$

The positive lower bound for the upper-wing volume at opposite pitch signs is available when the two projected directions are in the same directed high-ratio sector. With $z=\zeta(v)+(p/k)(y-3)$ and the same equation for $x$, the height coefficient in the line comparison is

$$
\frac{p+\lambda(1-p^2)}{k}=\frac{p_0}{kC}>0
$$

when the earlier pitch is positive. Thus the line has a lower height bound even when $p<0$. In an interval for $\lambda$ whose two endpoint denominators are positive, the concavity argument for the quotient again permits using the two endpoint heights. The zero-pitch cover above uses this observation in the case with constant $z$ on each line. The nonzero-pitch estimate is an analytic constraint for the remaining branch. [Opposite-pitch wing floor](BRIDGE_ROLL.md#a-common-pitch-sign-across-an-entire-high-ratio-sector) · [Height coefficient in Lean](WingAperture.lean)

For a quantitative signed range, suppose $V>23199586244/10^{10}$, $-3/25\le p<0$, $1/20\le p_0\le4/25$, $k\ge43/50$, $u\ge0$, and both projected normals lie in the same directed high-ratio sector with $\|n_0-n\|_2\le1/1000$. The opposite-pitch comparison gives $m>1/125$ at this threshold. If the portion in the current $z$ slab has volume at most $23/10$, subtract that cap. Otherwise the subset pitch restriction applies, and the two-slab comparison bounds this portion by $23078586244/10^{10}+41/10000$, using the earlier slab containing the whole body. For $p=0$ use the previous zero-pitch subset bound. Here $C>959/1000$, $1/20\le\lambda<294/1000$, $E<3/2000$, and $G>262/10000$ by the triangle bound. Inserting these constants in the signed lower wall forces $z>77/1000$ when $y\le3$ and $z>189/1000$ in the lower wing.

Every $z=0$ support still has $y>9/2$ in this signed range. If $u\le49/100$, the signed lower wall for $y\le9/2$ is at least

$$
\sqrt{2\lambda(43/50)(1/125)}
-(3/50)\lambda-\lambda^2/2-3/2000 .
$$

This is concave in $\lambda$ and strictly positive at $1/20$ and $294/1000$. For $u\ge49/100$, replace the square root by $\bigl(6\lambda^2(43/50)(49/100)(1/125)\bigr)^{1/3}$ and $3/50$ by $81/1000$, using $u<511/1000$. The four endpoint comparisons are strict by squaring or cubing. In the line-height comparison, for each fixed current pitch $p$ the function $\lambda=\tan(\arcsin p_0-\arcsin p)/\kappa$ increases with the earlier pitch. At the endpoints $p_0=1/20,\ 4/25$ the height denominators are both positive and equal to $p_0/(kC)$. Thus this signed strip provides explicit endpoint inputs to an interval comparison while keeping the current and earlier pitches paired. [Rational margins in Lean](WingAperture.lean)

The signed cover evaluates the two affine height inequalities on each transverse cell with $G\ge (6\lambda^2 k u/125)^{1/3}$ and rounds outwards. It includes the two ordered wall witnesses, the lower wall restriction $z>189/1000$, and the current $z=0$ witness above $9/2$. The last witness belongs to the same absolute placement, so its transformed $\zeta$ coordinate retains the actual slope $p/k$.

For the full interval $p\in[-3/25,0]$ and $u\ge11/25$, the primary cover visits 296 orientation boxes and 11,279 placement boxes and gives $2319962/10^6$. The alternate partition visits 288 and 10,981 boxes and gives $2319996/10^6$. These conditional bounds require strict two-wing protrusions, $k\ge43/50$, and the prior containing slab specified above. They also hold when the wing-mass threshold fails, because that threshold is below both caps.

Both comparisons on the same signed interval extend to $u\ge21/50$. The primary visits 4,594 orientation boxes and 209,557 placement boxes and gives $2319999/10^6$. The alternate visits 3,796 and 173,334 and gives $2319996/10^6$.

~~~sh
/tmp/sofa-zero-pitch-wing --negative-pitch-wing 120000 --min-advance 440000 --wall-box
/tmp/sofa-zero-pitch-wing --negative-pitch-wing 120000 --min-advance 440000 --wall-box --alternate
/tmp/sofa-zero-pitch-wing --negative-pitch-wing 120000 --min-advance 420000 --wall-box
/tmp/sofa-zero-pitch-wing --negative-pitch-wing 120000 --min-advance 420000 --wall-box --alternate
~~~

#### Exactly matching the earlier projected direction

Keep the bridge hypotheses above and suppose $n_0=n$, $1/100\le p_0\le4/25$, and $-3/25\le p\le0$. For negative $p$, average the two slab normals with weights cancelling longitudinal pitch and trim to a unit zero-pitch slab. The cross-product lines are transverse and have length at most $\sqrt2$. The norm of the averaged direction is at least $987/1000$, and the half-angle tangent of the two normals is below $1/6$. The two-slab layer formula therefore bounds the part in the current unit slab by

$$
\frac{23078586244}{10^{10}}
+\frac{(10/7)(13/1000)(1/6)}{1987/1000}
<\frac{4619}{2000}.
$$

For zero current pitch the zero-pitch subset bound is stronger. Thus $V>4639/2000$ gives $m>1/100$. The height comparison now has $E=0$ and $1/100\le\lambda<294/1000$. The triangle bound gives $G>131/10000$. Substitution in the lower wall forces $z>23/1000$ for $y\le3$, and $z>23/500$ throughout the lower wing and at its wall point. To localize the $z=0$ support, use the same split at $u=49/100$ as above. Test $\lambda=1/100,\ 294/1000$ with mass $1/100$ and zero error. The two square-root and two cube-root margins are positive, so $y>9/2$ at every $z=0$ support. These are valid inputs for a smaller earlier-pitch range when the [preceding angular sweep supplies the same direction](BRIDGE_ROLL.md#matching-a-later-bridge-direction-to-the-preceding-arc). [End-layer estimate](BRIDGE_ROLL.md#a-bisector-comparison-from-two-endpoint-normals) · [Rational margins in Lean](WingAperture.lean)

The exact covers on $-3/25\le p\le0$ and $u\ge11/25$ give conditional caps $2319993/10^6$ and $2319984/10^6$. The primary and alternate covers use 468 and 448 orientation boxes and 18,047 and 17,169 placement boxes, respectively. They assume $k\ge43/50$, both strict wings, and the matched full-slab normal as above.

~~~sh
/tmp/sofa-zero-pitch-wing --negative-pitch-wing 120000 --matched-slab --min-advance 440000 --wall-box
/tmp/sofa-zero-pitch-wing --negative-pitch-wing 120000 --matched-slab --min-advance 440000 --wall-box --alternate
~~~

For an application across poses, take an earlier positive-pitch full-slab crossing of the directed bisector with the two gated endpoints from the [angular patch argument](BRIDGE_ROLL.md#matching-a-later-bridge-direction-to-the-preceding-arc). At a later strict polar bisector with the same directed polar column, suppose $k\ge43/50$, $u\ge11/25$ and $-9/1000\le p\le0$. Its actual projected $z$ direction is inside the earlier patch since

$$
\frac{|u p|}{1+k-p^2}
\le \frac{(511/1000)(9/1000)}{1+43/50-(9/1000)^2}<1/399 .
$$

Continuity on the earlier arc supplies the matched containing slab with $p_0>1/100$. The signed cover therefore excludes this later pose above $58/25$. [Rational comparisons in Lean](WingAperture.lean)

#### Using the earlier bisector at a current polar pose

An earlier full slab normal exactly along the current directed polar bisector can also be used when the true projected direction has moved away from it. Keep $p\le0$, $u,k>0$ at the current polar pose. Let the earlier material normal be $(p_0,\kappa_0 Oe_z)$, where $O$ is the current orthogonal polar factor in the material plane and $e_z$ is the horizontal coordinate vector of the world $z$ row. Assume $1/50\le p_0\le4/25$ and set $t=p_0/\kappa_0$. Divide the earlier slab normal by $\kappa_0$ and carry it into the current world frame. Its three coordinates are

$$
b_x=u(t-p/(1+k)),\qquad
b_y=kt-p,\qquad
b_z=1-p^2/(1+k)+tp.
$$

This follows by using the transverse horizontal rows $O S e_x,O S e_z$ with $S=I-(u,p)(u,p)^{\mathsf T}/(1+k)$ and the transverse height row $-O(u,p)$. The earlier slab now has width $\sqrt{1+t^2}$ along this covector. The three coefficients are positive for $43/50\le k\le22/25$, $-3/25\le p\le0$, $0<u\le12/25$, and $1/50\le t\le163/1000$. The maximum $G$ on the upper wing of $b_z(z-1)+b_y(y-5)+b_x x$ again has $G^2\ge2b_z b_y m$ and $G^3\ge6b_x b_y b_z m$. Hence the earlier slab gives

$$
b_x x+b_y y+b_z z\ \ge\ b_z+5b_y+G-\sqrt{1+t^2}
$$

on the entire body. Substitute both affine material-line equations. The coefficient of height is $b_y+(u/k)b_x+(p/k)b_z=t/k$, giving the necessary height

$$
y\ \ge\
\frac{b_z(1-\zeta(v)+3p/k)+5b_y+(u/k)b_x(1+\tau(v))
      +(6b_xb_yb_z m_0)^{1/3}-\sqrt{1+t^2}}{t/k},
\qquad m_0=3/500 .
$$

The affine terms, the negative square root, and the geometric mean of the three positive affine coefficients are all concave in $t$. The lower height may therefore use the smaller of the two endpoint quotients with positive affine denominator. The opposite-pitch comparison gives $m>m_0$ whenever $V>23179586244/10^{10}$, because the earlier bisector and the current true projection lie in the same directed high-ratio sector. For $p=0$ the zero-pitch subset comparison gives the mass. This uses the earlier bisector for the entire signed range without a separate bound on the difference between the directions.

Two support bounds remain available. First use $b_z>97/100$, $b_y\ge kt$ and the triangle bound for $G$. For $y\le9/2$, $x\le1$, the lower wall for $b_z z$ is at least

$$
-t/20-t^2/2+\sqrt{2(97/100)(43/50)t\,m_0}.
$$

To see the linear coefficient, put $q=-p\in[0,3/25]$. The omitted term is at least $q(1/2-u/(1+k)-t-q/(1+k))\ge0$. Both endpoint values of the displayed concave expression are positive. Thus the $z=0$ support has $y>9/2$. For $x=0,\ y\le1$, the lower bound is $t(4k-t/2)+\sqrt{2(97/100)(43/50)t\,m_0}$ or larger, since the omitted $q$ term is nonnegative. This exceeds $81/1000$ using $t\ge1/50$ and $b_z\le1$, so the lower wall witness has $z>81/1000$.

## Small lateral components at low polar inclination

In a strict two-wing polar pose of a passage of volume greater than $23/10$, suppose $k=w_y\le22/25$. The general inclination theorem gives $k>43/50$. The signed polar displacement comparison gives $u+p>0$ and bounds the magnitude of a negative component by $3/25$. If either lateral component is at most $3/25$, reverse the corridor if necessary so this is $p=w_z$. Take a nonpositive component first when there is one. The other component $u$ is positive, and $-3/25\le p\le3/25$. Thus

$$
\sqrt{1-(22/25)^2-(3/25)^2}\ \le\ u\ \le\ \sqrt{1-(43/50)^2}<511/1000.
$$

The two comparisons use both ordered wall witnesses, the absolute three-interval mask and the fixed missing box at this pose. The paired-yaw envelope applies at volume above $23/10$. Outward orientation boxes use the exact polar factor and the stated inclination band. The primary visits 204 orientation boxes and 13,212 placement boxes with cap $2299999/10^6$. The alternate visits 198 and 11,859 with cap $2299994/10^6$. Hence **both lateral components exceed $3/25$** at every strict polar pose in this inclination band of a passage above $23/10$. This conclusion applies to arbitrary preceding and following motion. [Inclination theorem](FIRST_CROSSING.md#the-first-crossing-sine-at-volume-2310) · [Signed displacement](BRIDGE_WING_SIGNS.md#a-wing-and-the-opposite-clear-height-anchor) · [Absolute material-line comparison](BRIDGE_ROLL.md#an-absolute-comparison-using-the-gap-at-the-lower-wall)

~~~sh
/tmp/sofa-zero-pitch-wing --low-polar --small-component 120000
/tmp/sofa-zero-pitch-wing --low-polar --small-component 120000 --alternate
~~~

### Counting mass in the remaining positive range

In the positive branch, a wing has volume at least $V-23/10$ whenever the absolute pitch of the corresponding unit slab exceeds $15976/10^5$. Otherwise its complement in the unit slab would be a subset of volume greater than $23/10$ with too large a pitch. A pose box may count a wing if its pitch lower bound exceeds this cutoff. [Subset pitch theorem](JOINT_TURNS.md#a-volume-cap-inside-any-orthogonal-pair-of-slabs)

On each material line consider the three cases already used in the absolute bound, no upper wing, upper wing only, and both wings. In each case let $L$ be an upper bound on its occupied length and $E$ the sum of the virtual lengths of its counted wing intervals. Its occupied length plus its counted wing length is at most $L+\min(L,E)$. Integrate the maximum of these quantities over the material square. If the resulting outward bound is $U$ and $j$ wings are counted, then

$$
V+j(V-23/10)\le U,\qquad V\le\frac{U+j(23/10)}{1+j}.
$$

The integer code keeps the smaller of this quantity and the ordinary volume bound for the same placement box. The test uses the compulsory mass and the section-length capacity on the same cells, including the cap when both wings occupy one line. For a volume trial above $58/25$ one may take $u\ge p>0$ by reversal. The low inclination band gives $u\ge335/1000,\ p\le361/1000$, and the previous absolute comparison gives $u<12/25$. The counted-wing cover starts at $p=3/25$, with the smaller values covered by the small-component test. [Scalar inequalities in Lean](WingAperture.lean) · [Integer integration](poses/one_slab_gap.cpp)

In this band the two-wing line cap can use the actual inclination. Two occupied points in opposite wings on the same material line have longitudinal separation at least $4/k\ge50/11$. The paired-yaw bound gives $\kappa_*\sigma\le P(t)$ when the occupied length is $2t/\kappa_*$ and $1<t\le\sqrt2$. At length $2118/1000$, the comparison $P(t)<\kappa_*50/11$ follows by squaring the positive quantities in $t/\sqrt{t^2-1}<\kappa_*50/11-t$. Since $P$ decreases on this interval, every line occupying both wings has length below $2118/1000$. The counted-wing cover uses this bound in its third case. [Paired yaw](JOINT_TURNS.md#completing-the-yaw-range-with-the-other-bend) · [Exact comparison in Lean](WingAperture.lean)

When $p>0$, let $H_z$ be the world height on a material line of its crossing of $z=1$. If the line occupies both the core and the upper wing, the open interval $(H_z,5)$, when nonempty, lies in its occupied span and is empty of material. Apply the gap bound to the union of this gap and the lower-wall gap $(1,1+\tau(v))$ if the line occupies both wings. For a coefficient and placement box, use the inner gaps $(H_{z,\mathrm{hi}},5)$ and $(1,1+\tau_{\mathrm{lo}})$, each replaced by the empty interval if its length is nonpositive. Their union length is the sum of their nonnegative lengths minus the nonnegative overlap. Divide by an upper bound on $k$ before using the paired-yaw gap cap. For upper wing and core with the lower wing absent, apply the upper gap alone. The upper-wing-only case retains its uncut interval cap. [Gap comparison](BRIDGE_ROLL.md#an-absolute-comparison-using-the-gap-at-the-lower-wall)

### A larger missing box from the same two wall witnesses

At a positive low polar pose, write the displacement between the lower and upper wall witnesses as $(X,Y,Z)$, with $X,Z\in[0,1]$ and $Y\ge4$. Let $s=u+p$ and $\gamma_x=1-us/(1+k)$, $\gamma_z=1-ps/(1+k)$. These two coefficients are positive in the low-inclination range. In the polar horizontal frame the transverse displacement is $S(X,Z)-(u,p)Y$. It belongs to the difference diamond $|v_x|+|v_z|\le\sqrt2$. Adding its two coordinates yields

$$
\gamma_x X+\gamma_z Z\ge4s-\sqrt2 .
$$

Consequently $X\ge X_*=[(4s-\sqrt2-\gamma_z)/\gamma_x]_+$ and $Z\ge Z_*=[(4s-\sqrt2-\gamma_x)/\gamma_z]_+$. These estimates use only the actual orientation and apply to every ordered pair of wall witnesses. Their world midpoint is in the horizontal rectangle $[X_*/2,1/2]\times[1/2,1-Z_*/2]$. Denote its center by $(c_x,c_z)$ and its half-diagonal by $d$. The same chord exclusion gives a missing closed ball centered at $(c_x,3,c_z)$ of radius

$$
\min\bigl(1/2-d,\ 7/8-\sqrt{d^2+1/4}\bigr)
$$

when this number is positive. Indeed for $Y=4+h$ the midpoint height differs from three by at most $\min(1/2,h/2)$, while the original empty chord ball has radius at least $1/2+3h/8$. The distance plus the new radius is bounded by that quantity on $[0,1]$ by the two endpoint comparisons and convexity. For $h\ge1$ the comparison at one suffices. [Chord-ball bound](CHORD_YAW.md) · [Ordered witnesses](BRIDGE_ROLL.md#an-ordered-wall-chord-at-the-boundary)

For example, the rational frame $u=p=48/137$, $k=119/137$ has $X_*,Z_*>59/100$. Thus the missing ball contains the cube of side $2/5$ centered at $(159/400,3,241/400)$. Its volume is $8/125$. The exact cover computes outward midpoint bounds and an inward cube for each orientation box. On each material cell it subtracts the larger guaranteed intersection with the original fixed box or this orientation-dependent box. [Exact margins in Lean](WingAperture.lean)

Keeping $Y$ in the same displacement comparison also gives $Y\le Y_*=(\sqrt2+\gamma_x+\gamma_z)/s$. The lower witness has $y\ge5-Y_*$ and $z\le1-Z_*$. The upper witness has $x\ge X_*$ and $y\le1+Y_*$. Use these rectangular enclosures in the placement strips before testing volume. For an orientation box, replace $\gamma_x,\gamma_z,\sqrt2$ in $Y_*$ by upper bounds and $s$ by a positive lower bound. If $4s-\sqrt2$ already exceeds $\gamma_x+\gamma_z$ throughout a box, there cannot be an ordered pair of wall witnesses.

The horizontal displacement also enlarges the guaranteed missing ball. For the actual chord length $D$,

$$
D-Y=\frac{X^2+Z^2}{D+Y}
\ge \frac{X_*^2+Z_*^2}{Y_*+\sqrt{Y_*^2+2}}.
$$

Add $3/8$ times this lower bound to the radius obtained using $Y$. At the same rational frame as above, $Y_*<23/5$ and the denominator in this last expression is below $19/2$. With $X_*,Z_*>59/100$ the increase exceeds $1/40$. The resulting ball of radius $3/8$ about $(159/400,3,241/400)$ contains the larger cube of side $43/100$ and volume $79507/10^6$. [Additional exact margins in Lean](WingAperture.lean)

The sphere can be intersected on each material line. At $y=3$ write the horizontal offset from its center as $(x_0,z_0)$ and take $h=y-3$. The world offset on the line is $(x_0+uh/k,h,z_0+ph/k)$. Set $A=ux_0+pz_0$ and

$$
C=x_0^2+z_0^2-A^2=k^2(x_0^2+z_0^2)+(p x_0-u z_0)^2.
$$

The squared distance to the center is $((h+kA)/k)^2+C$. A radius $R$ gives the exact forbidden height half-length $k\sqrt{R^2-C}$ about $h=-kA$ when $C<R^2$. For coefficient and placement boxes, take the smaller of the two upper interval bounds on $C$. Round $R^2$ down and take a lower square root at the remaining nonnegative margin. If the resulting half-length is $\Delta$ and the height center has range $[m_-,m_+]$, the common deleted interval is $[m_+-\Delta,m_-+\Delta]$ in the $h$ coordinate. The interval implementation uses a lower square-root table at step $1/2000$ in squared radius and takes the greatest guaranteed length removed by either box or by the ball. This subtraction is on the same absolute core interval as the two wall gaps. The first full replay of the band $22/25\le k\le9/10$ left one unresolved tilt box, $u\in[341005,341089]/10^6$ and $p\in[293750,293867]/10^6$. With the ball section this box closes at cap $2319995/10^6$ after 2,281 placement boxes at mesh 72. The full replay of the band with this subtraction is running. [Completed-square identities in Lean](WingAperture.lean)

The Lean theorem polar_sphere_line_height_section in [WingAperture.lean](WingAperture.lean) derives the exact height interval from ball membership, including the nonnegative perpendicular-margin condition. The reverse implication is also formalized: polar_sphere_section_box_interval_sound proves that every height in the common interval from an outward center enclosure and a lower half-width lies inside the forbidden sphere. polar_sphere_miss_square_min_upper proves that the minimum of the two algebraically equivalent distance bounds remains an upper bound, given their pointwise interval-enclosure premises. polar_interval_product_corners verifies the real product hull from four endpoint products; polar_scaled_interval_multiplication_sound proves the scaled endpoint-product and directed-rounding step used by Bounds::operator*. polar_bounds_square_sound proves that the specialized min_abs/max_abs square enclosure contains the exact square. polar_bounds_sqrt_sound proves the Bounds.sqrt lower-root and upper-root-plus-one enclosure when its high radicand is below 2^62. polar_scaled_interval_add_sound, polar_scaled_interval_neg_sound, and polar_scaled_interval_sub_sound verify the fixed-scale endpoint rules for addition, negation, and subtraction. polar_scaled_interval_division_sound proves reciprocal enclosure followed by interval multiplication for positive denominator intervals. polar_cxx_rational_bounds_sound proves the directed enclosure used by rational(). polar_cxx_down_lower_all and polar_cxx_up_upper_all prove rounding bounds for signed numerators and positive denominators. A Lean model of the 31 greedy square-root bits proves the lower bound and, for inputs below 2^62, that the next integer square exceeds the input; since the table index is at most 800, this establishes floor-sqrt for its entries. polarCxxSphereBin and polar_cxx_sphere_bin_step_le formalize the 801-entry clamp and show that the bin's squared-radius step does not exceed available. polar_int_div_toNat connects positive signed-integer division to the natural-number quotient, and polar_sphere_table_half_lower_of_cxx_integer bounds the removed half-width by the true sphere-line half-width. polar_scaled_interval_multiplication_sound and polar_bounds_square_sound certify the exact-real interval containment for these operations. Remaining source-level links are the correspondence of C++ root/bin calls to their Lean models, bounds on square-root inputs for other callsites, machine-overflow checks, the placement partition and the volume integration.

The conditional lemma `polar_placed_wall_sqrt_inputs_safe` bounds all four integer-square-root arguments in `placed_wall_sphere` by $2^{62}$ when $dx,dz,dy$ are at most one corridor unit and the vertical witness span is at most six units. The source-specific arithmetic bridge is now proved by `polar_placed_wall_geometry_ranges` and `polar_placed_wall_sqrt_inputs_safe_of_geometry` in [WingAperture.lean](WingAperture.lean). Starting from $x_b,z_a\in[0,10^6]$, lower material height in $[-3,-2]$, and upper material height in $[2,3]$ (all scaled integers), the first theorem bounds the rounded horizontal offsets by $10^6$, the rounded height-center discrepancy by $10^6$, and the span by $6\cdot10^6$. The second composes these bounds with the four radicand inequalities. It includes the actual directed half- and quarter-rounding definitions used by C++.

The C++ witness routine preserves these premise intervals by intersection: `upper_x` starts in $[0,10^6]$; `lower_z` starts there and is reconstructed as $10^6-dz$ after tightening `dz=10^6-lower_z`; the lower and upper material heights start in $[-3,-2]$ and $[2,3]$. Lean now models the fixed-scale add, negate, subtract, multiply and divide operations used by `tighten_wall_coordinate`. `polar_cxx_tighten_coordinate_retains_point` proves that every exact coordinate satisfying the wall constraint stays in the returned interval, including the disjoint-image check, negative-coefficient normalization, outward quotient and final intersection. `PolarCxxPlacedWitnessSweep` matches the six coordinate updates in one row pass; `PolarCxxPlacedWitnessPass` composes two rows over two sweeps. Their range theorem proves the four radicands remain below $2^{62}$, and `polar_placed_wall_sqrt_calls_exact_of_cxx_pass` proves all four returned roots are exact floors. The generic point-retention theorem `polar_placed_wall_updates_retain_true_coordinates` also proves that exact wall witnesses stay in the endpoints when each outward candidate encloses its exact row constraint. The row coefficients, crossing/level coefficients and `axis_x_at_three` expression from `enclose_low_polar` now have Lean interval soundness, and `polarCxxNextBandPlacedWitnessCertificate` composes them with the witness pass for effective advance/pitch boxes whose tilt interval intersects the band. The support-bound and strip endpoint-pruning updates now also have conditional Lean soundness (`polarCxxRestrictPlacementSupport_retains_point`, `polarCxxRestrictPlacementStrip_retains_point`, and their list compositions). `polarCxxAllPlacements_contains_from_wall_supports` formally checks the exact C++ initial box under the four normalized support inequalities. Remaining links are to derive those support inequalities and the generated support/strip ranges for every feasible placement from an arbitrary passing body, and to derive the two exact wall contacts; the finite placement enumeration and volume integration remain separate C++ certificates.

For the current next-polar-band frame, the Lean theorem next_band_vertical_frame_sqrt_sound composes the radicand-range lemma with polar_bounds_sqrt_sound and proves the returned vertical interval contains the exact component for every tilt in the clamped band. The stronger theorem polar_enclose_low_polar_vertical_sound composes the endpoint square and sum bounds, the C++ max/min band clamp and that square-root enclosure; it proves the computed vertical interval contains k for every unit axis (u,p,k) represented by an accepted advance/pitch box. The Lean lemmas polar_bounds_square_endpoints_order and polar_bounds_sum_of_squares_order establish endpoint ordering for the two-square tilt bound before the source clamp.

### The total mass in the two end bands

In the same low inclination range the earlier variable-area theorem bounds the volume in the clear height interval $[1,5]$ by $2129999/10^6$. Thus the total end-band mass $E$ is at least $V-2129999/10^6$. This includes material inside the square tube at the two end heights. The same counted-length inequality applies with this common end mass.

On a line, clip the virtual core interval to $y\le1$ and $y\ge5$ and add the virtual lengths of the wings present in that case. These give an outward upper bound $A$ on the end-band length. If the case's total line cap is $L$, the sum of total and end-band lengths is at most $L+\min(L,A)$. Integrating the maximum across the three cases gives an upper bound $U_E$ on $V+E$, hence $V\le(U_E+2129999/10^6)/2$. The verifier evaluates this beside the exterior-wing score on the same placement box. [Clear-volume bound](BRIDGE_LAYERS.md#the-drift-of-the-entrance-tube-across-the-clear-interval) · [Counted-length and volume inequalities](WingAperture.lean)

The primary absolute cover has since excluded the entire low-inclination band at trial $58/25$. The counted-height comparison is being applied to the next band, with the ball-section subtraction on the same absolute core interval. [Primary low-polar cover](BRIDGE_ROLL.md#the-low-inclination-polar-orientation-domain) · [Next inclination band](BRIDGE_WING_SIGNS.md#the-sign-domain-up-to-inclination-910)

~~~sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/one_slab_gap.cpp -o /tmp/sofa-one-slab-gap
/tmp/sofa-one-slab-gap --low-polar --wing-volume
/tmp/sofa-one-slab-gap --low-polar --wing-volume --next-polar-band
/tmp/sofa-one-slab-gap --low-polar --wing-volume --next-polar-band --alternate
~~~

## A larger polar neighborhood in the next inclination band

The same ordered supports exist in the strict polar case. At each placement, use both the orientation-dependent ball and the placement-contracted wall ball below. Keep the larger of their guaranteed section cuts and the fixed-box cuts. For the clear-height bound use the smaller of the centered cap and the moments at the actual translation.

The volume test also retains the two direct capacities for the counted wing mass and the end-band mass. A column with whole occupied length at most $L$ and end-band capacity $A_E$ contributes at most $\min(L,A_E)$ to the end mass in that case. Take the maximum over the permitted choices of occupied intervals before integrating. The same calculation with the counted wings gives $U_F$. If $j>0$ wings are counted and the clear cap is $C$, the two necessary estimates are $V\le23/10+U_F/j$ and $V\le C+U_E$. The checker uses both beside the weighted sums of total and counted lengths.

The two covers exclude the closed positive polar neighborhood $w_x\in[339500,342500]/10^6$ and $w_z\in[291500,296000]/10^6$ at trial $58/25$ in the inclination band $22/25\le w_y\le9/10$. Both visit 63 tilt boxes. They use 18,245 and 17,989 placement boxes and return $2319998/10^6$ and $2319999/10^6$. This contains the earlier unresolved tilt box and a surrounding set of positive width. Full-band coverage remains open.

```sh
/tmp/sofa-one-slab-gap --placed-polar-neighborhood
/tmp/sofa-one-slab-gap --placed-polar-neighborhood --alternate
```

## Closing the previous residual orientation box

A previous interval cover left
$$
w_x\in[329667,329751]/10^6,\qquad
w_z\in[297500,297617]/10^6 .
$$
Here $k=w_y=\sqrt{1-w_x^2-w_z^2}\in[88/100,9/10]$. For each material line, union the common forbidden intervals from the fixed core box and both chord balls before subtracting their total length. This combines overlapping cuts at the same absolute placement. The cover checks every placement in this whole orientation box, uses both ordered wall witnesses, and counts the compulsory wing mass and end-band mass directly. Its centered clear-height cap is $2125546/10^6$.

The residual-box checker has two independent default placement partitions. Earlier thread-storage logs from a pre-replay executable reported caps $2319986/10^6$ and $2319847/10^6$. Rebuilding from the current repository source gives these outputs instead; the last two lines are mesh-refined placement partitions:

```text
Clear volume cap 2125546/1000000, 613 placements, volume cap 2319917/1000000.
Clear volume cap 2125546/1000000, 607 placements, volume cap 2319857/1000000.
Clear volume cap 2125546/1000000, 697 placements, volume cap 2319750/1000000.
Clear volume cap 2125546/1000000, 625 placements, volume cap 2319946/1000000.
```

The 53- and 71-mesh runs reproduce the latter two lines. All four partitions give strict caps below $58/25$; the strongest current cap is $2319750/10^6$. This conditionally excludes the entire displayed orientation box for a strict two-wing polar pose; it does not close the full inclination band.

**Reusable local exclusion.** In the strict two-wing branch, retain the hypotheses established above (the trial-volume consequences, paired-yaw bounds, earlier-slab support and ordered wall witnesses). If the normalized polar direction satisfies
$$
w_x\in[329667,329751]/10^6,\qquad w_z\in[297500,297617]/10^6,
$$
then the four certified placement covers give the universal local cap $V\le2319750/10^6<58/25$. In particular no passage with $V>58/25$ can have a strict two-wing pose in this box. This conclusion is only for the displayed orientation box. The older values $2319986/10^6$ and $2319847/10^6$ came from a pre-replay executable; the current source record above supersedes them. The finite placement cover is checked by the C++ interval/integer verifier. Lean checks the scalar inequalities and section/mass identities, but does not formalize the finite enumeration or its geometric premises.

I also tested an alternate sphere-section enclosure. For fixed frame $(u,k,p)$, the squared distance to the line axis is the convex quadratic $k^2(x^2+z^2)+(px-uz)^2$ in the two horizontal offsets, so its maximum on an offset rectangle is bounded by the largest outward corner value. Compiling with `-DPOLAR_CORNER_DISTANCE` gives 609 and 601 placement boxes with caps $2319921/10^6$ and $2319988/10^6$. These visit slightly fewer boxes but do not improve the standard cap, so the full-band jobs continue to use the standard enclosure.

The supporting clear-volume and mass inequalities are recorded in [BridgeLayers.lean](BridgeLayers.lean), [WingAperture.lean](WingAperture.lean) and [JointBands.lean](JointBands.lean). All three files replay under Lean 4.36.0; `JointBands.lean` exits successfully and its reported declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. The finite placement enumerations are C++ interval certificates, not Lean-checked theorems.

[PolarBandSweep.lean](PolarBandSweep.lean) separately checks the exact integer pitch partition [-190000,361000] in 19 consecutive slices of width 30000; it proves that the C++ truncating midpoint stays inside every ordered integer interval, so each closed recursive split has no gap. It also proves that clipping the pitch endpoint at the advance endpoint retains every admissible pair with p≤u, and that a slice rejected because its lower pitch exceeds the upper advance contains no such pair. Finally, 22/25≤k≤9/10 implies 190000/10^6≤1-k^2≤225600/10^6. The theorem next_band_vertical_sqrt_input_range bounds the radicand in enclose_low_polar to [774400,810000]/10^6, so its upper endpoint times the scale is below 2^62. These lemmas verify the input grid and root range; the analytic derivation of the admissible parameter region, recursive run, placement bounds and volume cap still require separate proofs and the C++ certificate.

```sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/one_slab_gap.cpp -o /tmp/sofa-one-slab-gap
/tmp/sofa-one-slab-gap --placed-polar-residual
/tmp/sofa-one-slab-gap --placed-polar-residual --alternate
/tmp/sofa-one-slab-gap --placed-polar-residual-mesh 53
/tmp/sofa-one-slab-gap --placed-polar-residual-mesh 71
lake env lean results/orourke-3d-sofa/upper/WingAperture.lean
lake env lean results/orourke-3d-sofa/upper/JointBands.lean
lake env lean results/orourke-3d-sofa/upper/BridgeLayers.lean
lake env lean results/orourke-3d-sofa/upper/PolarBandSweep.lean
```

To replay the optional corner-distance comparison, add `-DPOLAR_CORNER_DISTANCE` to the compile command and use the two default `--placed-polar-residual` invocations.

The first two full-band runs used the maximum of individual chord-hole cuts. They were stopped after primary reached 7,424 polar boxes and alternate reached 5,632, with no terminal coverage certificate. Their partial logs remain in thread storage for reference.

A first full-band trial with interval-union subtraction reached 1,280 tilt boxes and 209,539 placement boxes before it was stopped. I had called it slower than the original passes by comparing unlike time windows. The verified process start times show that comparison was wrong. Two independent union-based full-band runs are still active. At 10:11 (+0500) on 2026-12-03, primary process 25170 had reached 5,120 tilt boxes and 1,707,683 placement boxes. Alternate process 38953 remained at 3,840 tilt boxes and 986,877 placement boxes; its log had not advanced since 09:42 (+0500), but a live sample showed it spending CPU inside `cover_placements` and `Integrator::missing_sphere_section`. Both processes were still CPU-active.

At 10:20 (+0500), the logged counts were unchanged. A fresh live sample of process 25170 also showed active work in `cover_placements` and `Integrator::missing_sphere_section`; neither process has been restarted.

At 10:48 (+0500), both jobs had advanced: primary process 25170 reached 5,376 tilt boxes and 1,950,317 placement boxes; alternate process 38953 reached 4,096 and 1,207,784. Both remained CPU-active.

At 11:44 (+0500), they were still advancing: primary reached 5,632 tilt boxes and 2,200,103 placement boxes; alternate reached 4,608 tilt boxes and 1,613,543 placement boxes. Both remained CPU-active.

At 13:59 (+0500), primary process 25170 had reached 7,680 tilt boxes and 3,267,253 placement boxes; alternate process 38953 had reached 5,376 tilt boxes and 2,320,163 placement boxes. A live process check showed both still CPU-active. Neither log has a terminal full-band certificate yet, so this is progress only and the band remains open. In the same session, `lake env lean` exited successfully for `WingAperture.lean`, `JointBands.lean`, and `BridgeLayers.lean`.

At 14:20 (+0500), both processes were still CPU-active and the completed-tilt counters were unchanged. Live stack samples placed both inside `cover_placements` → `Integrator::cap` → `missing_sphere_section`; this is an expensive in-progress placement cover, not evidence of a completed or stalled run. No terminal certificate had appeared. `PolarBandSweep.lean` now checks that the initial pitch slabs and their recursive closed splits have no gaps, and that the inclination band maps to the exact squared-tilt interval supplied to the frame builder.

At 14:41 (+0500), primary had advanced to 7,936 tilts and 3,499,766 placement boxes. Alternate remained at 5,376 tilts and 2,320,163 boxes; its live stack was still inside `cover_placements` and `missing_sphere_section` at 99% CPU. Neither run had printed a terminal cap.

## Source freshness of the full-band jobs

A source audit on 2026-12-03 found that the two still-running jobs above execute `/Users/v.glushak/.bb/thread-storage/thr_z23mjxg3my/sofa-union-holes-current`, whose modification time is 06:27 (+0500). The current `one_slab_gap.cpp` was last modified at 10:09 (+0500), so those jobs are not attested to the current source snapshot. Keep their counters as exploratory history; do not use a future terminal cap from them as a current-source certificate without reconciling the source difference.

To preserve the full-band effort without stopping those jobs, a fresh primary replay was built at 14:49 (+0500) from the then-current source. Its source SHA-256 is `07d6762726bae14114c15b0c677cb603788316f242414f4a2b526fbb26f4969a` and binary SHA-256 is `2a1da59f4485df179d0a1d0db300c795359f9ca0dfa5a4d62b88ca1ff031ae22`. Build with `c++ -std=c++17 -O3` and run `sofa-union-holes-current-source-r1 --low-polar --wing-volume --next-polar-band`. This run is PID 69837 (BB exec session 25402). At 14:52 (+0500) its first progress line reported 256 tilt boxes and 34,972 placement boxes; a live process sample showed it inside `cover_placements` and `missing_sphere_section`. The earlier two jobs remain untouched. Reconcile the old source snapshot if recovering a comparable historical certificate is useful.

At 15:00 (+0500), the source-current primary had reached 768 tilt boxes and 116,364 placement boxes. The session output and its saved progress log agree; the process remained active.

At 15:04 (+0500), the source-current primary advanced to 1,024 tilt boxes and 163,120 placement boxes. By 15:17 (+0500), it had reached 1,792 tilt boxes and 304,632 placement boxes; at 15:21 (+0500), it reached 2,048 and 356,716. At 15:30 (+0500), it reached 2,304 and 417,306; at 15:37 (+0500), it reached 2,560 and 467,892; at 15:40 (+0500), it reached 2,816 and 522,274; at 15:46 (+0500), it reached 3,072 and 579,778; at 17:29 (+0500), it reached 3,328 and 647,048; at 18:01 (+0500), it reached 4,096 and 877,376; at 18:27 (+0500), it reached 4,352 and 1,018,130. Session output and the saved log agree; the process remains active with no terminal cap.

At 18:13 (+0500), PID 69837 remained at 4,096 tilts and a live stack sample placed it inside `cover_placements` → `Integrator::cap` → `missing_sphere_section`. At 18:17 it remained CPU-active with no new completed-tilt line; at 18:36 it remained at 4,352 completed tilts, with another live sample inside `missing_sphere_section`.

At 18:56 (+0500), the source-current primary advanced to 4,608 tilts and 1,240,791 placement boxes. Session output and saved progress log agree; no terminal cap has appeared.

At 19:14 (+0500), `polar_interval.hpp` was hardened so endpoint products in `Bounds::operator*` and the specialized `square` are formed in `Wide`; r1 (PID 69837) remains an archived-code run and does not include that change. The modified arithmetic is covered by `int64_endpoint_product_fits_wide` together with the scaled interval multiplication and square lemmas in `WingAperture.lean`. A fresh r2 binary was built at 19:25 (+0500) and launched as PID 67567 (BB exec session 44210) with the same full-band arguments. Its source hashes are `one_slab_gap.cpp` `07d6762726bae14114c15b0c677cb603788316f242414f4a2b526fbb26f4969a`, `polar_interval.hpp` `eb5e2e4db2f03f15a729d52adb891bb1a89e64c5c38136e65cb409fe7ade761e`, and `polar_moments.hpp` `d7c53e3fc0734b07e3fe08059d7bdcc8e8427ee25edd705e38f6525b8b08cb2b`; binary SHA-256 is `2590f112b031b8d284bdc7635fdaddb49f66cae0361483b4eed096fdee34b3dc`. The three earlier processes were left running.

At 19:43 (+0500), r2 emitted its first progress line: 256 tilt boxes and 34,972 placement boxes. At 19:49 it reached 512 tilts and 81,844 placements; at 19:56 it reached 768 and 116,364; at 20:12 it reached 1,024 and 163,120. The session output is mirrored in `sofa-union-holes-current-source-r2-next-band-primary.log`; PID 67567 remains active.

At 19:54 (+0500), r2 had not completed another 256-tilt batch; a live stack sample showed it active inside `missing_sphere_section` in `Integrator::cap`. No terminal result had appeared.

`int64_endpoint_product_fits_wide` shows that products of any signed-64-bit endpoints, including the magnitude of the minimum value, fit within signed 128-bit range. This removes intermediate product overflow from the revised multiplication and square operators; bounds on rounded 64-bit outputs and on other fixed-width additions are still required.

```text
$BB_THREAD_STORAGE/sofa-union-holes-current-next-band-primary.log
$BB_THREAD_STORAGE/sofa-union-holes-current-next-band-alternate.log
```

The local mesh 53 and 71 residual-box proofs are complete and reproducible. Check both process IDs and these logs before continuing. If a full pass ends with one residual tilt, test the closed tilt box with `--placed-polar-residual-mesh`, retaining the clear cap, both wall witnesses and the direct mass capacities. A completed primary and alternate pass, or a finite closure of every remaining box, is needed to claim the band.

At 20:41 (+0500) on 2026-12-03, I independently rebuilt the residual checker from the repository source and reran mesh 53 and mesh 71. They returned `Clear volume cap 2125546/1000000, 697 placements, volume cap 2319750/1000000` and `Clear volume cap 2125546/1000000, 625 placements, volume cap 2319946/1000000`. The corresponding source hashes still match the recorded r2 build. `lake env lean results/orourke-3d-sofa/upper/WingAperture.lean` also exits successfully with the new geometry-to-radicand theorems.

The source-current full-band primary (PID 67567, `$BB_THREAD_STORAGE/sofa-union-holes-current-source-r2-next-band-primary.log`) remains running. At 20:41 it was CPU-active inside `missing_sphere_section`; its last progress line is still 1,024 tilt boxes and 163,120 placement boxes. This is a long in-progress placement integration, not a completed band certificate. Older-source processes remain separate and are not evidence for the current source.

At 20:55 (+0500), the Lean interval model was extended to arbitrary finite successful update sequences, including alternating direct lower-z clips and complementary `dz` clips. `polar_placed_wall_sqrt_inputs_safe_of_updates` now derives the radicand bounds from those successful update sequences; replaying `lake env lean results/orourke-3d-sofa/upper/WingAperture.lean` exits with code 0 and no warnings. The full-band PID remains live and CPU-active in `missing_sphere_section`, with no progress line past 1,024 tilts / 163,120 placements and no terminal certificate.

At 20:59 (+0500), `polar_cxx_integer_sqrt_floor_exact` was added and checked. Composed with the witness-update radicand bounds, `polar_placed_wall_sqrt_calls_exact_of_safe_metrics` proves the four integer roots in `placed_wall_sphere` are exact floors, matching the C++ loop that tries bits $2^{30},\ldots,2^0$. The same full-band process remains live; it has produced no further completed-tilt line since 20:12, and a recent stack sample still places it inside `missing_sphere_section`. Treat the run as active but uncompleted, not as a full-band result.

At 21:01 (+0500), `polar_placed_wall_sqrt_calls_exact_of_updates` was added as the single end-to-end composition from successful witness-interval update sequences to exact integer-root results. The Lean file replays with exit code 0. PID 67567 remains CPU-active; the last completed-tilt count remains 1,024 with 163,120 placements, and no terminal output has appeared.

At 21:46 (+0500), the C++ witness update itself was formalized at the interval-operation level. The Lean model now performs the same image-overlap test, sign normalization, outward division and endpoint intersection as `tighten_wall_coordinate`; `polar_cxx_tighten_coordinate_retains_point` proves a true coordinate satisfying the exact wall constraint is never cut away. `polarCxxPlacedWitnessSweep` and `polarCxxPlacedWitnessPass` encode the source order of six updates per row, two rows per sweep, and two sweeps. Their range proof feeds `polar_placed_wall_sqrt_calls_exact_of_cxx_pass`, which proves every placement-sphere integer root is an exact floor below the fixed-width limit. The full Lean file replayed successfully without warnings.

The generic theorem `polar_placed_wall_updates_retain_true_coordinates` lifts true-point retention through direct and reflected updates when each outward coefficient/rest/required interval encloses its exact value. The composition `polar_placed_wall_witness_pass_certificate` proves both returned-interval inclusion for the two exact wall witnesses and exact floor roots, assuming the wall-contact equations and placement-axis interval. `polarCxxNextBandPlacedWitnessCertificate` supplies the actual low-polar row and axis formulas for effective frame boxes. `polarCxxAllPlacements_contains_from_wall_supports` derives the initial C++ placement box from normalized lower/upper wall supports plus a normalized $z=0$ support, and `polarCxxWallSupportedPlacementPruning_retains_point` carries the same translation through support-bound and strip clips. Remaining geometric claims are to establish those support points and exact wall-contact equations for every passing body and to show generated support/strip ranges enclose its projections; finite placement integration is still not formalized. At 23:57 the full-band process PID 67567 remained live near full CPU in `missing_sphere_section`; its last completed count remains 1,024 tilts / 163,120 placements, with no terminal certificate.

At 00:26 (+0500) on 2026-12-04, the placement pruning lemmas replayed in Lean with exit code 0. `polarCxxRestrictPlacementSupport_retains_point` checks the four support-bound endpoint updates; `polarCxxRestrictPlacementStrip_retains_point` checks both coupled strip updates; the list theorem composes them in source order. The full-band PID 67567 is still live at 100% CPU inside the sphere-section integration, but its logged count remains 1,024 tilts / 163,120 placements and it has no terminal certificate.

At 00:28 (+0500), the support-pruning soundness was replayed again as part of the full Lean file. Under the exact necessary linear support inequalities and strip projections, the actual directed integer `down`/`up` formulas retain any real crossing/level pair; the support and strip list theorems then prove preservation through the whole two-phase placement-pruning loop. The outstanding geometric premise is to derive those support/strip inequalities from an arbitrary traversable body and prove the C++ initial placement box `all_placements` contains every candidate. PID 67567 remains live and CPU-active with no counter beyond 1,024 tilts / 163,120 placements.

At 01:13 (+0500), `polarCxxAllPlacements_contains_supported_translation` and `polarCxxWallSupports_bound_initial_translation` were added to the end-to-end chain. From the exact inequalities for a lower-wall point, an upper-wall point, and a $z=0$ support point, Lean proves the C++ initial `crossing/level` intervals contain the normalized placement. The full file replays with exit code 0. The source proof that every relevant K4 trajectory supplies these three supports and contact equations remains open. PID 67567 is still live inside `missing_sphere_section` after 1,024 tilts / 163,120 placements; no full-band result is available.

At 01:22 (+0500), `polarCxxWallSupportedPlacementPruning_retains_point` was replayed in the full Lean file: under the normalized wall-support premises and pointwise-valid support/strip ranges, it carries the same actual translation from `all_placements` through the entire interval-pruning phase. The full-band PID 67567 remains CPU-active at 1,024 tilts / 163,120 placements, with no terminal cap.

At 01:25 (+0500), the full Lean replay exited 0 after checking the initial-box and pruning composition. The initial-box theorem is conditional on the exact lower-wall, upper-wall and $z=0$ support equations; the pruning theorem then preserves the same translation through all endpoint clips. PID 67567 remains active at full CPU, but the log is still at 1,024 tilts / 163,120 placements with no terminal certificate.

## Locating the two wall witnesses in a one-wing placement

At a lower-wing boundary normalize the full slab to $0\le z\le1$ and use the ordered wall witnesses $a=(0,y_a,z_a)$ and $b=(x_b,y_b,1)$. Here $0\le y_a\le1$, $5\le y_b\le6$, and $0\le z_a,x_b\le1$. The upper witness remains in the closed corridor when the upper wing disappears. The argument uses the [ordered wall chord](BRIDGE_ROLL.md#an-ordered-wall-chord-at-the-boundary) of an actual passage.

Let $u=w_x>0$, $k=w_y>0$, and write $\tau,\zeta$ for the crossing and level offsets of the central material line. Its world horizontal position at height three is $(X_0,Z_0)=((2-\tau)u/k,\zeta)$. For the transverse entries $r_x,r_y,r_z$ of the three rotation rows the inverse transverse coordinates are

$$
v_i=r_{x,i}(x-X_0)+r_{y,i}(y-3)+r_{z,i}(z-Z_0).
$$

Both witnesses satisfy $|v_i|\le1/2$. Their difference satisfies $|r_{x,i}x_b+r_{y,i}(y_b-y_a)+r_{z,i}(1-z_a)|\le1$. For each absolute placement box these inequalities contract the rectangles for $(y_a,z_a)$ and $(y_b,x_b)$. For a coefficient interval of fixed sign, isolate that term and divide its necessary range by the coefficient interval. Replacing all other terms by outward ranges preserves the actual pair. If a required interval misses the resulting enclosure, that pose box contains no such pair.

Let $(c_x,c_z)$ be the center of the horizontal midpoint rectangle after contraction, and let $d$ bound its half-diagonal. Write $Y=y_b-y_a$. The height error from three is at most $\min(1/2,(Y-4)/2)$. The [chord ball](CHORD_YAW.md#a-common-ellipsoid-for-cross-wing-chords) has radius at least $3D/8-1$ for $D=|b-a|$. About $(c_x,3,c_z)$ we obtain a common radius of at least

$$
\min\left(\frac12-d,\ \frac78-\sqrt{d^2+1/4}\right)
 +\frac{3(X_-^2+Z_-^2)}{8U},
$$

where $X_-\le x_b$, $Z_-\le1-z_a$ are nonnegative and $U\ge D+Y$. The endpoints of the minimum come from $Y=4,5$. For $Y=4+h$ with $0\le h\le1$, convexity bounds $\sqrt{d^2+h^2/4}$ by its secant between zero and one. For $Y\ge5$ use the height error $1/2$ and the available radius at five. The extra radius is from $D-Y=(x_b^2+(1-z_a)^2)/(D+Y)$. An independent bound is $3Y_-/8-1-\sqrt{d^2+d_y^2}$ plus the same extra radius, where $Y_-$ is a lower gap bound and $d_y$ is the contracted midpoint height error. Take the larger radius. [Scalar radius inequalities](WingAperture.lean)

For a rational example take $p=27/365$, $\kappa=364/365$, $(u,k)=\kappa(4600,9471)/10529$, and $n=(8319,8200)/11681$. Use the positive quarter-turn of $n$ in the transverse row formulas and put $(\tau,\zeta)=(3/5,3/4)$. The first transverse row alone gives $z_a>7/50$ and $x_b>97/100$. To see this, put $e=-r_{x,1}X_0-r_{z,1}Z_0$. At the lower witness $v_1\ge-1/2$ and $y_a-3\le-2$, so $r_{z,1}z_a\ge-1/2+2r_{y,1}-e$. At the upper witness $v_1\le1/2$ and $y_b-3\ge2$, so $-r_{x,1}x_b\ge-1/2+2r_{y,1}+r_{z,1}+e$. Both coefficients on the left are positive. The midpoint rectangle has center $(197/400,157/200)$ and squared half-diagonal $(3/400)^2+(43/200)^2$. The minimum in the radius formula exceeds $71/250$. Since $D^2\le38<(25/4)^2$, the added radius exceeds $7/250$. The resulting ball excludes the closed cube of side $9/25$ centered at $(197/400,3,157/200)$. All eight vertices lie inside the same carried tube and inside the clear square prism. The cube therefore removes $729/15625$ from that static mask. The rational checker also exhibits points of the carried tube on both witness faces. [Exact rational example](poses/wing_aperture.py)

### A displacement polygon without a placement restriction

At the same rational orientation allow all placements with the two wall witnesses. Write $X=x_b$ and $Z=1-z_a$. The signs of the two material height coefficients are opposite. From $y_b-y_a\ge4$ and the two material difference inequalities we obtain

$$
(-r_{x,1})X-r_{z,1}Z\ge4r_{y,1}-1,
\qquad
r_{x,2}X+r_{z,2}Z\ge-4r_{y,2}-1 .
$$

The following outward polygon works for the rational frame and for every frame whose row entries differ from it by at most $1/20000$.

$$
0\le X,Z\le1,
\qquad
655X-710Z\ge37,
\qquad
619X+701Z\ge431 .
$$

Its four vertices are $(1,0)$, $(1,309/355)$, $(431/619,0)$ and the intersection of the two oblique lines. Checking their squared distances from $(4/5,43/100)$ gives a horizontal midpoint distance below $121/500$ from $(2/5,157/200)$. Convexity gives the same strict bound throughout the polygon. All four vertices also have $X>9/25$. In the common-radius formula take $U=6+25/4$. With these bounds the radius exceeds $13/50$. Hence the closed cube of side $3/10$ about $(2/5,3,157/200)$ is empty for every such orientation and every placement with the two witnesses. Its intersection with the actual tube can be subtracted from the core mask. [Rational inequalities and polygon vertices](poses/wing_aperture.py) · [Radius margins in Lean](WingAperture.lean)

### Keeping height in the displacement polygon

Put $b_-=1-y_a$ and $b_+=y_b-5$. Keep all four variables $(X,Z,b_-,b_+)$ in the unit cube and strengthen the last two polygon inequalities to

$$
655X-710Z\ge37+259(b_-+b_+),\qquad
619X+701Z\ge431+357(b_-+b_+).
$$

The same orientation margins give both coefficients of $b_-+b_+$. Each point of this polytope has an associated midpoint $m=(X/2,3+(b_+-b_-)/2,1-Z/2)$ and guaranteed chord-ball radius $R=1/2+3(b_-+b_+)/8$. Both depend affinely on the four variables. A point that lies strictly inside all the vertex balls lies inside the ball for every point of the polytope, by the triangle inequality for convex combinations. Thus the intersection of the vertex balls is a position-independent forbidden region.

Enumerate the vertices by intersecting every nonsingular group of four planes from the ten walls and retaining the feasible intersections. This gives 14 vertices. For the cuboid with center $(41/100,3,78/100)$ and half-sides $(16/100,22/100,15/100)$, the smallest squared slack over all vertex balls is $11/5000$. The largest distance to each ball center occurs at a cuboid corner, so the entire cuboid is empty for the same orientation neighborhood and for every placement. Its volume is $132/3125=0.04224$. Intersect it with the carried tube when deducting it from the core mask. [Exact vertex and corner checks](poses/wing_aperture.py)

### Keeping the translation in the clear-volume cap

Use the [non-bisector quadrant formula](BRIDGE_LAYERS.md#direct-clear-volume-cap-for-a-non-bisector-frame) with row offset $e_i=r_{x,i}(1/2-X_0)+r_{z,i}(1/2-Z_0)$ at height three. The two violations for row $i$ are still counted in their respective corner quadrants. If $L=(|r_{x,i}|+|r_{z,i}|-1)/2$, replace the two opposite copies of $P(L,s)$ by $P(L+e_i,s)$ and $P(L-e_i,s)$, and make the same replacement in the three inclusion-exclusion terms. This retains the actual translation in $U_w=\int_{3-w}^{3+w}c(y)\,dy$. The uniform area bound $C$ still uses the centered horizontal intersection by Brunn–Minkowski. Thus the same placement obeys both bounds

$$
V_{\rm clear}\le\frac{27}{52}U_1+\frac{25}{52}U_{5/4}+\frac{17439}{35152}C,
\qquad
V_{\rm clear}\le\frac{1131}{1000}C+\frac34 U_1 .
$$

The second follows from the [station inequality with a middle-half deduction](HEIGHT_DENSITIES.md#using-the-actual-lateral-position-of-the-two-tubes). Its coefficient depends only on the normalized section inequalities. The chamber still gives nonempty clear-height sections between the ordered witnesses. For the rational example the first centered bound is $2.0656684312\ldots$, and the placed first bound is $2.0003362505\ldots<2001/1000$. The fixed box, contracted ball and clear bound can all be used at the same absolute placement. [Rational check](poses/wing_aperture.py) · [Outward moments](poses/polar_moments.hpp)

### Counting several gaps and both mass obligations

On a material line split the core interval at the guaranteed inner intersections with the fixed box and the common ball. Together with the entrance-wing interval this leaves at most four pieces. Classify a section by its first and last occupied pieces. A line can use any of the intervening pieces. Between its extreme occupied points every intervening geometric gap is empty. For the transition from the lower wing one can use the greater of the outward interval separation and $[\tau(v)]_+$ in world height. The other gaps lie wholly past $y=1+\tau(v)$ and are disjoint from this forced wall gap. Dividing the sum of guaranteed gap lengths by $k$ gives a lower bound $g$ for missing length inside the material span. Thus $\sigma\ge\ell+g$ and the [paired yaw cap](BRIDGE_ROLL.md#an-absolute-comparison-using-the-gap-at-the-lower-wall) applies with this combined $g$. [Disjoint-gap measure inequality in Lean](JointBands.lean)

Let $E$ count both height-end bands outside $[1,5]$ and $F$ count the lower wing. For each case and transverse cell use the outward capacities $A_E,A_F$, the rounded line cap $L$, and the joint objective $L+\min(L,A_E)+\min(L,A_F)$. Integrate the maxima over the first and last pieces, once for each individual mass and once for the joint objective. For volume $V>23/10$ and slab ratio at least $4/5$ the [orthogonal core bound](JOINT_TURNS.md#a-volume-cap-inside-any-orthogonal-pair-of-slabs) gives $F\ge V-23/10$. The clear bound gives $E\ge V-V_{\rm clear}^{\rm cap}$. If the integrated joint bound is $J$, then $3V\le J+23/10+V_{\rm clear}^{\rm cap}$. The individual end and wing integrals also give independent caps. [Counted mass inequalities in Lean](WingAperture.lean)

The two placement and transverse partitions exclude both recorded boxes for all passing volumes above $23/10$. Both boxes have positive transverse perpendicular sign and assume the ordered wall witnesses and the full $z$ slab. The calculation allows every placement consistent with those assumptions. All interval endpoints and returned caps in the table are integers in millionths.

| $u$ | $p$ | Transverse ratio | First cap | Alternate cap |
| --- | --- | --- | --- | --- |
| $[435585,435642]$ | $[70906,71000]$ | $[966917,967073]$ | 2299625 | 2299480 |
| $[435931,435989]$ | $[73906,74000]$ | $[999838,1000000]$ | 2299777 | 2299167 |

The first box came from the static cover of $|p|\in[0.068,0.071]$. The second came from the centered clear-volume cover of $|p|\in[0.071,0.074]$. The new passes close these recorded boxes. A completed cover of either full pitch band is still required.

The ordered wall supports also hold in the strict simultaneous-wing case, from the connected core between the two wings. The placement contractions, forbidden ball and clear-volume moments therefore still apply when the upper interval is allowed. The lower-wing mass is at least $V-23/10$ on both orientation boxes, since the complementary part fits an $x$ slab with pitch magnitude above $15976/10^5$. For lines using both wings the universal chord cap is $2212/1000$. The upper interval is counted separately in the end mass. The primary two-wing caps are $2299978/10^6$ and $2299982/10^6$. The alternate caps are $2299881/10^6$ and $2299868/10^6$. These also exclude both orientation boxes above $23/10$ with both wings allowed. The wider simultaneous-wing orientation domain remains open. [Lower-wing mass and three-interval comparison](#the-residual-positive-tilt-box)

The same method covers the entire enclosing orientation box $u\in[435585,435989]/10^6$, $p\in[70906,74000]/10^6$ and $r\in[966917,1000000]/10^6$, with the positive perpendicular sign, at trial $58/25$. The two partitions each visit 63 orientation boxes. They use 5,567 and 5,536 placement boxes and give respective caps $2319999/10^6$ and $2319996/10^6$. The argument requires the ordered witnesses and allows both wings throughout this orientation range.

```sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/one_slab_gap.cpp -o /tmp/sofa-one-slab-gap
/tmp/sofa-one-slab-gap --one-wing-residual
/tmp/sofa-one-slab-gap --one-wing-residual --alternate
/tmp/sofa-one-slab-gap --both-wings-residual
/tmp/sofa-one-slab-gap --both-wings-residual --alternate
/tmp/sofa-one-slab-gap --ordered-wings-neighborhood
/tmp/sofa-one-slab-gap --ordered-wings-neighborhood --alternate
python3 results/orourke-3d-sofa/upper/poses/wing_aperture.py
lake env lean results/orourke-3d-sofa/upper/JointBands.lean
lake env lean results/orourke-3d-sofa/upper/WingAperture.lean
```

## The residual positive-tilt box

The earlier broad cover starting at $u=23/50$ left

$$
u\in[460000,460099]/10^6,\qquad
p\in[140000,140078]/10^6,\qquad
r\in[864647,864843]/10^6
$$

with an upper enclosure $2320993/10^6$. That upper enclosure was inconclusive. On this box $k<22/25$, so both pure wall gaps and the line cap $2118/1000$ apply. They use the world $z$ slope directly and require no polar-angle assumption. The corresponding full $x$ slab omits a lower-wing mass at least $V-23/10$, since $u>15976/10^5$. The geometric hypotheses are the two ordered wall witnesses, which hold at the one-slab boundary and at a simultaneous-wing pose.

With the combined gap and counted lower-wing length, the two exact partitions give $2319970/10^6$ and $2319881/10^6$ over 180 and 174 placement boxes. Both signs of the transverse perpendicular are covered. These caps exclude the recorded box at trial $58/25$. The separate clear-volume cap and the polar missing box from the preceding section are specific to a polar pose and are absent from this calculation.

~~~sh
/tmp/sofa-zero-pitch-wing --positive-residual
/tmp/sofa-zero-pitch-wing --positive-residual --alternate
~~~

## An exact loss in a common mask

The following example gives a positive measure of material allowed by two endpoint poses with both wall witnesses, but excluded by every continuous connection inside a specified orientation neighborhood. It demonstrates the passage constraint on two endpoint masks for a high-ratio one-slab interval.

Use world coordinates at a reference rotation $R_0$ as temporary material coordinates. In these coordinates take

$$
a=(-1/2,-101/100,0),\quad b=(1,203/50,1),\quad
c=(1/5,-1/20,1/2),\quad q=(0,0,1/2).
$$

In the entrance material frame let $p=600/10009$, $\kappa=9991/10009$, $n=(20,21)/29$, and $f=(-21,20)/29$. Define $e=(\kappa,-pn)$ and $f_0=(0,f)$. The rows of $R_0$ are $(5e+12f_0)/13,\ (12e-5f_0)/13,\ (p,\kappa n)$. The frame $e,f_0,(p,\kappa n)$ is orthonormal of determinant minus one. The transformation of its first two rows has determinant minus one, so $R_0$ is a proper rotation. Both transverse material coordinates of the points and of the following box fit in $[-3/200,197/200]$, where translating that square to the center leaves the displacements unchanged.

$$
P=[-1/60,1/60]\times[-1/250,1/250]\times[0,1].
$$

Write $U(t)$ for the yaw with rows $(\cos\theta,\sin\theta,0)$, $(-\sin\theta,\cos\theta,0)$, and $(0,0,1)$, where $\cos\theta=(1-t^2)/(1+t^2)$, $\sin\theta=2t/(1+t^2)$. The two endpoint orientations are $U(\pm T)R_0$ with $T=1/50$. Use the continuous translation for which $x(b)=1,\ y(a)=1/250,\ z(a)=0$. At both endpoints $b$ lies on the opposite wall $z=1,\ 5\le y\le6$. The segment from $a$ to $c$ crosses the lower wall $x=0$ at $0\le y\le1$. In fact the polygonal arc $a,c,b$ fits for every $t\in[-T,T]$, since $c$ stays in the lower corner cube, $a$ stays in the lower wing and $b$ stays in the middle tube. These claims follow from $|\sin\theta|\le2T$ and $\cos\theta\ge(1-T^2)/(1+T^2)$ throughout. The common endpoint mask also contains the segment $[a,q]$ and all of $P$. For the segment, it suffices to check the endpoints and the height of the lower-wall crossing if its endpoints lie on opposite sides. For the box, its vertices lie in the convex core at $-T$ and in the convex lower wing at $T$. Thus the example has a connected subset spanning the common mask's two wall witnesses, with the entire positive-volume test region attached to it.

Now allow every rotation $R$ whose first two rows, expressed as $RR_0^{-1}$, differ in each entry by at most $1/1000$ from those of some $U(t)$, $t\in[-T,T]$. For the box center $q$, the unperturbed excesses over one in (1) are

$$
\frac{2t(203/50-t)}{1+t^2},\qquad
\frac{1/100-t-(201/100)t^2}{1+t^2},
$$

respectively. For $h=3/1000$, the first excess dominates all row and point errors on $[h,T]$. The second exceeds all corresponding errors on $[-T,0]$ and $[0,h]$. For instance, the errors in the second component are at most

$$
\frac{1}{1000}\|q-a\|_1
+\frac{s_*+1/1000}{60}+\frac{1+1/1000}{250}+\frac1{2000},
$$

where $s_*=2T$ or $2h$ on the two intervals. The first component uses $\|b-q\|_1$, with the cosine bound on the $x$ coefficient and sine bound on the $y$ coefficient. The exact replay compares these bounds to the three positive numerator lower bounds divided by $1+T^2$. This covers every orientation in the stated neighborhood and every point in the box. The whole box lies outside $\mathcal A_-$. Since its endpoint memberships differ, the common-mask volume bound decreases by at least $|P|=1/3750$ for connections in the specified neighborhood containing $a,b$. The example gives a conditional loss in a two-pose mask. The unconditional bound for $K_4$ is still $2329/1000$.

Run the exact rational comparisons and the Lean proofs from the repository root.

~~~sh
python3 results/orourke-3d-sofa/upper/poses/wing_aperture.py
lake exe cache get Mathlib.Analysis.Convex.SpecificFunctions.Pow
lake env lean results/orourke-3d-sofa/upper/WingAperture.lean
~~~

## Replay audit: residual orientation box (2026-12-04)

I rebuilt the residual-box verifier from the current repository source and independently reran both default placement partitions and both mesh refinements. The source hashes were `one_slab_gap.cpp` `07d6762726bae14114c15b0c677cb603788316f242414f4a2b526fbb26f4969a`, `polar_interval.hpp` `eb5e2e4db2f03f15a729d52adb891bb1a89e64c5c38136e65cb409fe7ade761e`, and `polar_moments.hpp` `d7c53e3fc0734b07e3fe08059d7bdcc8e8427ee25edd705e38f6525b8b08cb2b`. The four runs returned:

| Placement partition | Visited boxes | Certified cap |
| --- | ---: | ---: |
| Default | 613 | $2319917/10^6$ |
| Alternate | 607 | $2319857/10^6$ |
| Mesh 53 | 697 | $2319750/10^6$ |
| Mesh 71 | 625 | $2319946/10^6$ |

All four exact rational caps are strictly below $58/25=2320000/10^6$. The strongest current local cap is $2319750/10^6$, from mesh 53. The earlier archived outputs $2319986/10^6$ and $2319847/10^6$ are preserved in thread-storage logs, but they came from a pre-replay executable and are not the current-source results.

Reproduction from the repository root:

```sh
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/one_slab_gap.cpp -o /tmp/sofa-one-slab-gap
/tmp/sofa-one-slab-gap --placed-polar-residual
/tmp/sofa-one-slab-gap --placed-polar-residual --alternate
/tmp/sofa-one-slab-gap --placed-polar-residual-mesh 53
/tmp/sofa-one-slab-gap --placed-polar-residual-mesh 71
lake env lean results/orourke-3d-sofa/upper/WingAperture.lean
lake env lean results/orourke-3d-sofa/upper/PolarBandSweep.lean
```

The Lean replays of `WingAperture.lean` and `PolarBandSweep.lean` exit successfully. The former checks the scalar section and mass inequalities, interval arithmetic, witness-update retention, and conditional placement containment; `residual_box_current_caps_below_trial` in the latter checks the exact rational comparisons in the table. The C++ runs check the finite placement partitions and outward volume integrations. The geometric assumptions needed to apply this local certificate to a passage (strict two-wing pose, earlier-slab support, paired-yaw hypotheses, and ordered wall witnesses) remain explicit; this is not a global $K_4$ upper bound or an exact-supremum result.

The full next-polar-band jobs were left running. The counter snapshot at the residual-box replay is historical; a later live poll is recorded at the end of this page. The older-source jobs are progress records only; their eventual output cannot certify the current source without replay.

The normalized affine contact equations, exact-real support range, integer interval enclosure for `support_bounds`, and compact closed-contact limit step are now checked in Lean. The remaining application gap is existence of all three supports simultaneously at one relevant pose and soundness of the generated strip projection ranges for those same points.

## Formal boundary contacts and affine placement equations

`CompactContacts.lean` now formalizes two independent limit steps. `compact_motion_k4_boundary_contacts` takes three material-point sequences in a compact body, a continuous pose map, and closed lower-wall, upper-wall, and $z=0$ contact conditions at times tending to a boundary time. It returns three material points in the same body satisfying all three closed conditions at that one limiting pose. The subsequences are chosen independently; this is sufficient because the three contacts need not be the same material point.

The file also defines the continuous translation that subtracts the body's minimum world $z$ coordinate. `continuous_compactBodyMinimum` proves the minimum varies continuously on the whole time domain, and `compactFloorNormalize_preserves_unit_z_slab` proves the normalized body remains in $0\le z\le1$ when the original body is in $z\ge0$ with vertical span at most one. This normalization supplies a $z=0$ support, but it does not by itself preserve a separate $z=1$ witness: if the minimum was positive, translating it to zero moves that upper witness below one. The three-contact certificate therefore still needs a simultaneous full-width support argument in the unshifted pose, or a proof that the normalization shift is zero.

`polarCxxRigidPose_wall_contact_equations` in `WingAperture.lean` derives the affine equations for both wall points from one common rigid-pose formula. The new `polarCxxWallSupport_linear_range` then combines the lower point at $x=0$ and the upper point at $z=1$ into the exact real support interval underlying C++ `support_bounds`. With $a=k/u$, $q=p/k$, $w>0$, and $R=(|g_{\tau,0}+wg_{\zeta,0}|+|g_{\tau,1}+wg_{\zeta,1}|)/2$, it proves

$$
4-a+w-2wq+\min(0,1-wq)-R\le\tau+w\zeta
\le w+2wq+\max(0,wq-1)+R.
$$

The lower endpoint uses the upper-wall witness and the upper endpoint uses the lower-wall witness. `polarCxxSupportBounds_encloses_wall_support` proves the outward interval and integer endpoints of the support pruning range for weights `{3,4,5,6}`. For strips, `polarCxxSupportVerticesHull4_contains_corner_projections` checks the four interval-projected corners, `polarCxxSupportVerticesHull4_matches_source_fold` identifies the hull with the C++ `support` loop, and the three low-, upper-, and floor-support vertex theorems enclose the exact transformed corners from `wall_support_strips` when the frame intervals contain the actual slopes. `polarCxxWallSupportStripWithFloor_from_contacts` then combines their three hull ranges, the low/high/floor intersection, and the shared rounded radius into the actual pointwise strip premise used by placement pruning. This closes the arithmetic and interval strip step conditionally on the ordered wall contacts, floor support, their coordinate ranges, and the frame-row enclosure.

For the strip source, the exact lower-wall corner pairs are $(y-1,z+q(3-y))$ for $y\in[\texttt{lower\_y\_min},1]$, $z\in[\texttt{lower\_wall\_z},\texttt{lower\_z\_max}]$. The upper-wall pairs are $(y-1-(k/u)x,1+q(3-y))$ for $x\in[\texttt{upper\_x\_min},1]$, $y\in[5,\texttt{upper\_y\_max}]$. The $z=0$ pairs are $(y-1-(k/u)x,q(3-y))$ for $x\in[0,1]$, $y\in[\texttt{zero\_support\_y},6]$. These are the three affine rectangle maps encoded by the vertex-enclosure theorems; the intersection and radius propagation into the `PlacementStrip` pointwise condition is now composed by `polarCxxWallSupportStripWithFloor_from_contacts`.

The remaining application gap is geometric: obtain all three supports simultaneously at the same relevant polar pose for an arbitrary high-volume passage, derive their coordinate ranges from the corridor, and identify the interval frame rows with the actual material basis. The existing boundary compactness theorem transfers closed contact sequences to a limit, while the connected-core argument supplies the ordered wall chord at a boundary pose; the simultaneous full-width/floor contact hypotheses still need proof.

The intersection and common-radius arithmetic is now composed in `polarCxxIntersectSupportHullsWithReach_contains`; `polarCxxWallSupportStripWithFloor_pointwise_of_hull_bounds` packages that result as the exact `polarCxxPlacementStripPointwise` premise used by pruning. These are conditional on low, upper, and floor hulls each bounding the same placement with the shared expansion. The next proof step is to derive those three hull bounds from the corresponding affine contact rectangles and `polarCxxWallSupportReach_sound`, then connect the contacts to an arbitrary passage.

The formal files replay successfully with:

```sh
lake env lean results/orourke-3d-sofa/upper/CompactContacts.lean
lake env lean results/orourke-3d-sofa/upper/WingAperture.lean
```

The remaining geometric gap is now explicit: prove that the high-volume passage has, at one relevant polar pose, the ordered $x=0$ and $z=1$ contacts from the connected-core argument together with a simultaneous $z=0$ support. Then prove the generated strip projections enclose those same witnesses. The boundary compactness lemma transfers existing closed contacts to a limit; it does not create the missing simultaneous full-width support.

At 02:07 (+0500) on 2026-12-04, a live poll confirmed that the full-band jobs remain active. PIDs 25170 and 38953 advanced to 11,008 tilts / 6,465,499 placements and 8,192 / 5,066,254. Source-current r2 PID 67567 remains at 1,024 / 163,120, and r1 PID 69837 remains at 4,608 / 1,240,791. All four processes still consume CPU; no terminal certificate has appeared.

At 02:29 (+0500), the counters were unchanged. Live stack samples of source-current r2 PID 67567 and primary PID 25170 showed both executing `cover_placements` → `Integrator::cap` → `missing_sphere_section`. Both remain active computations inside a costly placement integration, not terminal or idle jobs; I left all four processes untouched.

At 02:44 (+0500), primary PID 25170 advanced to 11,264 tilts / 6,714,184 placements. Alternate 38953 remains at 8,192 / 5,066,254; source-current r2 67567 remains at 1,024 / 163,120; source-current r1 69837 remains at 4,608 / 1,240,791. A new sample of PIDs 67567 and 38953 still placed both in `missing_sphere_section` under `cover_placements` / `Integrator::cap`. All four jobs remain CPU-active; there is no terminal certificate.

At 02:55 (+0500), counters were unchanged and PID 67567 remained CPU-active; a fresh stack sample again showed `cover_placements` → `Integrator::missing_sphere_section`. The computation is still live and was left running.

At 12:36 (+0500) on 2026-12-04, primary PID 25170 had advanced to 14,080 tilts / 9,886,791 placements, and alternate PID 38953 to 11,264 / 8,248,782. Source-current r2/r1 remained at 1,024 / 163,120 and 4,608 / 1,240,791. Fresh samples of PIDs 67567 and 38953 still showed `missing_sphere_section` under `cover_placements`; all four processes were CPU-active, with no terminal certificate.

At 12:55 (+0500), primary PID 25170 was at 14,336 / 10,192,796; alternate remained 11,264 / 8,248,782, and source-current r2/r1 remained 1,024 / 163,120 and 4,608 / 1,240,791. A live sample again put source-current r2 inside `Integrator::missing_sphere_section` under `cover_placements`. No job has emitted a terminal full-band certificate.

At 13:46 (+0500), alternate PID 38953 advanced to 11,520 tilts / 8,552,592 placements. Primary PID 25170 and both source-current jobs remained at their prior counters. All four were CPU-active; source-current r2's stack sample was again inside `missing_sphere_section`.

At 14:17 (+0500), primary PID 25170 advanced to 14,592 / 10,525,196; alternate and both source-current counters were unchanged. A fresh sample again placed source-current r2 in `cover_placements` → `Integrator::missing_sphere_section`. All four jobs remain active without terminal certificates.

At 15:08 (+0500), primary PID 25170 advanced to 14,848 / 10,860,078 and alternate PID 38953 to 11,776 / 8,874,003. Source-current r2 PID 67567 remains at 1,024 / 163,120; r1 PID 69837 remains at 4,608 / 1,240,791. All four processes still consume CPU; no full-band certificate has appeared.

## Proof checkpoint: ordered polar chord ranges

The new Lean declarations near the end of [WingAperture.lean](WingAperture.lean) formalize the range calculation in `polar_chord_box`.

For a lower-wall contact and an upper-wall contact, let their world displacement be $(X,Y,Z)$. The corridor gives $X,Z\in[0,1]$ and $4\le Y\le6$. Write $s=u+p$ and

$$
\gamma_x=1-\frac{u(u+p)}{1+k},\qquad
\gamma_z=1-\frac{p(u+p)}{1+k}.
$$

If $a,b$ are the two canonical transverse coordinates and satisfy

$$
a+b=\gamma_xX+\gamma_zZ-sY,
\qquad |a|+|b|\le\sqrt2,
$$

then `polar_ordered_wall_chord_projection_bounds` proves

$$
4s-\sqrt2\le\gamma_xX+\gamma_zZ,
\qquad sY\le\sqrt2+\gamma_x+\gamma_z.
$$

### Analytic tilt restriction from the ordered chord

The first inequality also bounds the polar orientation before any placement integration. Since $X,Z\in[0,1]$ and both coefficients are positive,

$$
4s-\sqrt2\le\gamma_xX+\gamma_zZ\le\gamma_x+\gamma_z
=2-\frac{s^2}{1+k}.
$$

For a unit axis $(u,k,p)$ with $k\ge0$, $k\le1$, so $s^2/(1+k)\ge s^2/2$. Thus

$$
s^2+8s\le4+2\sqrt2,
\qquad
s\le\sqrt{20+2\sqrt2}-4<\frac{39}{50}.
$$

`polar_ordered_chord_tilt_sum_bounds` checks the exact algebraic threshold and rational consequence in Lean. In the next band, where $k\le9/10$, `polar_ordered_chord_next_band_sum_lt_31_40` strengthens it to

$$
10s^2+76s\le38+19\sqrt2,\qquad
s\le\frac{\sqrt{7296+760\sqrt2}-76}{20}<\frac{31}{40}.
$$

`polarCxxLowPolarMaterialChord_tilt_bounds` composes the generic result with the real low-polar frame and entrance-square transverse bounds, so both restrictions apply to an actual material chord under the stated pose/contact hypotheses. They are necessary orientation conditions, not unconditional volume bounds; the interval feasible-box guard remains stronger on individual boxes.

### Joint lower bound for the horizontal chord square

The placement sphere used $X_*^2+Z_*^2$ from separate coordinate minima. The same weighted chord inequality also gives, for positive weights and $R=4s-\sqrt2>0$,

$$
X^2+Z^2\ge\frac{R^2}{\gamma_x^2+\gamma_z^2}.
$$

`polarCxxPolarChordCauchySquareLower_sound` checks the directed integer floor of this bound using the outward weight endpoints. `polarCxxPolarChordStrengthenedSquareLower_sound` proves that taking the maximum with the old separate-minimum square remains valid. `polarCxxPolarChordDiameter_encloses_chord` checks the source `isqrt(yMax^2+2)+1`, and `polarCxxPolarChordGain_encloses_geometric_increment` proves the rounded `3/8` radius increment stays below the true chord excess.

I replayed the fixed placed-polar residual with both the pre-change source snapshot and the Cauchy-strengthened source, keeping the mesh the same:

| Mesh | Baseline peak / placements | Cauchy peak / placements |
| --- | ---: | ---: |
| 53 | $2319750/10^6$ / 697 | $2319955/10^6$ / 673 |
| 71 | $2319946/10^6$ / 625 | $2319853/10^6$ / 615 |

Both remain below the residual target $2320000/10^6$. The adaptive certificate's reported peak is not monotone in this change: at mesh 53 the larger parent box closes at a higher diagnostic cap even though fewer placements are visited. This is a conditional local result, not an improved universal $K_4$ bound.

The baseline source snapshot `one_slab_gap-r1.cpp` has SHA-256 `07d6762726bae14114c15b0c677cb603788316f242414f4a2b526fbb26f4969a`; its binary `sofa-cauchy-baseline-20261204` has SHA-256 `b5f89fd96040252e949990d320f07888ad05e1c858b867d76ded2a9b4a1b6cc3`. The strengthened source `one_slab_gap.cpp` has SHA-256 `f0ece8bc563a342b515433cb39a0add0c800a3dca22971f69bdf5874906fb38e`; the interval header with `down_wide_denominator` has SHA-256 `a655bdf500c0acaf5f1b98b8716e37ee9065a4dd188e30e6aedcfe61a0782c42`; its binary `sofa-cauchy-enhanced-20261204` has SHA-256 `d65970209a2845d515cbeb0d793ab79e9decc13b3a6195f5d937f67b2d12db8d`.

Rebuild from the checkout root and replay both meshes:

```sh
c++ -std=c++17 -O3 -I results/orourke-3d-sofa/upper/poses /Users/v.glushak/.bb/thread-storage/thr_z23mjxg3my/one_slab_gap-r1.cpp -o /Users/v.glushak/.bb/thread-storage/thr_z23mjxg3my/sofa-cauchy-baseline-20261204
c++ -std=c++17 -O3 results/orourke-3d-sofa/upper/poses/one_slab_gap.cpp -o /Users/v.glushak/.bb/thread-storage/thr_z23mjxg3my/sofa-cauchy-enhanced-20261204
/Users/v.glushak/.bb/thread-storage/thr_z23mjxg3my/sofa-cauchy-baseline-20261204 --placed-polar-residual-mesh 53
/Users/v.glushak/.bb/thread-storage/thr_z23mjxg3my/sofa-cauchy-enhanced-20261204 --placed-polar-residual-mesh 53
/Users/v.glushak/.bb/thread-storage/thr_z23mjxg3my/sofa-cauchy-baseline-20261204 --placed-polar-residual-mesh 71
/Users/v.glushak/.bb/thread-storage/thr_z23mjxg3my/sofa-cauchy-enhanced-20261204 --placed-polar-residual-mesh 71
```

The interval theorem `polarCxxPolarChordFrameIntervals_contain_exact_weights` proves that the exact C++ interval formulas for `tilt_sum`, `x_weight`, and `z_weight` contain $s,\gamma_x,\gamma_z$ whenever the input intervals contain $u,p,k$ and the vertical interval is nonnegative. `polarCxxPolarChordRequired_exact` checks the exact lower endpoint `4*tilt_sum.lo - 1414214` from multiplying by rational four. The directed floor/ceiling lemmas then prove `polarCxxPolarChordWallRanges_contains_contacts`; `polarCxxPolarChordSourceRanges_contains_contacts` composes these results with the source interval expressions. It also proves `required ≤ x_weight.hi + z_weight.hi`, so a feasible ordered pair cannot trigger the `polar_chord_box` early rejection. Thus every computed field of the C++ `WallRanges` initializer encloses the respective coordinate of this ordered contact pair under the displayed hypotheses.

The row and diamond link is now checked in Lean. `polarCxxRealLowPolarRows_projected_coordinates` proves the exact sum identity and inverse 45-degree relation for the real row formulas. `polar_unit_square_diagonal_l1` derives $|a|+|b|\le\sqrt2$ from two material row coordinates in $[-1,1]$. `polarCxxRealLowPolarRows_material_frame_orthonormal` proves that the low-polar rows and $(u,k,p)$ are orthonormal when the axis is unit; `polarCxxRealLowPolarRows_right_handed` proves the ordered frame is positively oriented. `polarCxxRealLowPolarRows_material_transverse_bounds` transports unit bounds on the two transverse material coordinates to the row projections. These lemmas compose in `polarCxxPolarChordSourceRanges_from_transverse_square`, `polarCxxPolarChordSourceRanges_from_material_displacement`, and `polarCxxPolarChordSourceRanges_from_entrance_square_points`; the last derives the transverse difference bounds directly from four points in the entrance unit square.

The written polar-bisector factorization in [BRIDGE_ROLL.md](BRIDGE_ROLL.md#a-signed-constraint-at-the-first-polar-bisector) is the positive factor $I-(u,p)(u,p)^T/(1+k)$ composed with the signed $45$-degree material-square symmetry. Its rows match `polarCxxRealLowPolarRows`, whose orthonormality and handedness are now Lean-checked. `polarCxxPolarChordSourceRanges_from_entrance_square_points` derives the transverse difference bounds from four material endpoint coordinates in `[0,1]`; the longitudinal difference is unrestricted. The written connected-core argument in [BRIDGE_ROLL.md](BRIDGE_ROLL.md#an-ordered-wall-chord-at-the-boundary) supplies an ordered pair at a strict simultaneous-wing pose and by closed limits at its boundary. The remaining application is to paste these geometric arguments with the exact orientation box accepted by the full cover and finish its volume integration. These lemmas prove no new unconditional volume bound.

The changed Lean file replays successfully with `lake env lean results/orourke-3d-sofa/upper/WingAperture.lean`. The full next-polar-band volume integrations remain live and have not produced a terminal result.

At 15:59 (+0500) on 2026-12-04, the previous four full-band PIDs were absent and their logs ended at progress counters without a terminal certificate. I rebuilt the primary binary from the recorded current source snapshot and started a fresh primary/alternate pair. Source SHA-256 values are `one_slab_gap.cpp` `07d6762726bae14114c15b0c677cb603788316f242414f4a2b526fbb26f4969a`, `polar_interval.hpp` `eb5e2e4db2f03f15a729d52adb891bb1a89e64c5c38136e65cb409fe7ade761e`, and `polar_moments.hpp` `d7c53e3fc0734b07e3fe08059d7bdcc8e8427ee25edd705e38f6525b8b08cb2b`; binary SHA-256 is `7eb725bc887dfe6b5ace9a44f8c45f26b2bab413ecab36d359014f5517e35510`. The primary is PID 34655 / BB session 59861 and the alternate is PID 34654 / BB session 46269, both with `--low-polar --wing-volume --next-polar-band` (plus `--alternate` for the latter). At 16:01 both were above 98% CPU; their logs had not yet emitted the first 256-tilt progress line. Continue polling these handles; no certificate is available yet.
At 16:06 (+0500), primary PID 34655 remained above 98% CPU but had not emitted a completed-tilt line. Alternate PID 34654 emitted 256 tilts / 27,744 placements. The saved logs are `sofa-union-holes-current-restart-20261204-primary.log` and `sofa-union-holes-current-restart-20261204-alternate.log` in BB thread storage. Both handles remain live; neither has a certificate.

At 16:19 (+0500), primary PID 34655 had reached 256 tilts / 34,972 placements and alternate PID 34654 had reached 512 / 73,056. Both remain CPU-active on the current source and the logs match the live session output; neither has a terminal cap.

At 16:24 (+0500), both sessions remained live near 100% CPU. Primary was at 512 tilts / 81,844 placements; alternate remained at 512 / 73,056. `lake env lean results/orourke-3d-sofa/upper/WingAperture.lean` exited successfully after the material-frame and entrance-square lemmas were added. Neither volume run has emitted a terminal certificate.

At 16:41 (+0500), both sessions were still live. Primary advanced to 768 tilts / 116,364 placements; alternate to 768 / 118,400. No terminal certificate has appeared.

At 16:46 (+0500), both processes remained active with those counters. Fresh macOS samples placed most sampled stacks in `Integrator::cap` / `Integrator::missing_sphere_section` and 128-bit division helpers, confirming ongoing placement-section work rather than idle processes. The sample files are in BB thread storage; no cap has been emitted.

At 16:54 (+0500), primary PID 34655 advanced to 1,024 tilts / 163,120 placements; alternate PID 34654 remained at 768 / 118,400. Both handles were CPU-active and no terminal certificate had appeared.

At 17:07 (+0500), primary advanced to 1,280 tilts / 209,539 placements and alternate to 1,024 / 165,555. Both handles remained live; neither log had a terminal cap.

At 17:02 (+0500), primary advanced to 1,280 tilts / 209,539 placements and alternate to 1,024 / 165,555. Both runs remain live with no terminal certificate.

## Reverification checkpoint: Cauchy chord floor and wide arithmetic

At 18:22 (+0500) on 2026-12-04, I reran `lake env lean results/orourke-3d-sofa/upper/WingAperture.lean` after the final wide-arithmetic lemmas were added; Lean exited successfully (source SHA-256 `aefc3a4207f18bb55024d7eacd0503b24ec176f978b6f654bce46d56e29b605f`). The checked statements show that, under the ordered-contact hypotheses, the Cauchy lower floor is nonnegative and at most 2,000,000 scaled units; when each outward weight endpoint is at most 10,000,000, the squared denominator fits below `2^63`, and the bounded numerator fits signed 128-bit arithmetic. The C++ helper rejects nonpositive divisors and out-of-range quotients. This closes the arithmetic-safety gap for this local bound, not the geometric witness gap or the full orientation-cover proof.

I rebuilt the current C++ source (`one_slab_gap.cpp` SHA-256 `49568530611f48fd64ddf61e3359c0e428602b4b01868143acde9478a70650ef`; `polar_interval.hpp` SHA-256 `a655bdf500c0acaf5f1b98b8716e37ee9065a4dd188e30e6aedcfe61a0782c42`; binary `sofa-cauchy-enhanced-current-20261204` SHA-256 `cb09521b358e69e8cfe0c4101e01c484427e0a86760c93f8bbe5f8e661025802`) and repeated the residual comparison. The current outputs exactly reproduce the prior table: mesh 53 baseline/enhanced peaks `2.319750` / `2.319955` with 697 / 673 placements; mesh 71 `2.319946` / `2.319853` with 625 / 615 placements. These mesh-dependent local peaks remain below `2.320000`; they are diagnostic residual caps, not a monotone sequence or a global volume bound.

The full next-polar-band runs were left active. At the last poll, primary PID 34655 was at 2,304 tilts / 417,306 placements, alternate PID 34654 at 2,048 / 380,977, and the Cauchy-enhanced PID 92451 had emitted 256 / 34,856. Their live logs are `sofa-union-holes-current-restart-20261204-primary.log`, `sofa-union-holes-current-restart-20261204-alternate.log`, and `sofa-cauchy-enhanced-20261204-full-primary.log` in BB thread storage; none had emitted a terminal certificate. Next analytical step: prove that the ordered connected-core chord witness applies on every orientation cell retained by the full cover, then connect that cellwise forcing to a formally checked aggregate volume estimate. Until then, the local chord increment is conditional and the known global interval is unchanged.

## Unit-axis refinement of the ordered-chord tilt cutoff

The scalar ordered-chord inequality is
$$
4s-\sqrt2\le 2-\frac{s^2}{1+k},\qquad s=u+p>0.
$$
The unit-axis identity gives $u^2+p^2\ge s^2/2$, hence $k^2\le1-s^2/2$. If $s\ge773/1000$, this forces $k<838/1000$, so $1+k<1838/1000$. But then
$$
4(773/1000)-99/70
\; - \; \left(2-\frac{(773/1000)^2}{1838/1000}\right)
=\frac{1447}{514640}>0,
$$
contradicting the chord inequality and $\sqrt2<99/70$. The new Lean theorem `polar_ordered_chord_tilt_sum_lt_773_1000` proves $u+p<773/1000$ under the same ordered-contact and entrance-square hypotheses, without assuming $k\le9/10$. The source applies this only as a necessary-contact rejection: `polar_chord_box` returns impossible when the outward lower endpoint of `advance + pitch` is at least 773,000 millionths. Lean replay passed with `WingAperture.lean` SHA-256 `ffac58c46bede3000a7e50db59a800771b49f3ad1286a965e874747121ad703c`; the C++ source SHA-256 is `e6064a28ce56e43203dff482a8d5333bab7a25360fc2aff922a02c54466bab4e`, and the rebuilt binary `sofa-cauchy-tilt-cut-20261204` has SHA-256 `2c43f20ef2a89856b007e30ad8a92fe3fdc8dc1e166b1a847abdc38ea5891c91`.

The current binary's local residual replays remain unchanged: mesh 53 gives cap $2319955/10^6$ after 673 placements; mesh 71 gives $2319853/10^6$ after 615 placements. This confirms the cutoff does not affect these two residual frames. It is an orientation-domain pruning lemma, not a volume-bound improvement. The three long full-band processes were started before this guard was added and still run without it; at 18:41 (+0500), primary PID 34655 was at 2,816 tilts / 522,274 placements, alternate PID 34654 at 2,304 / 433,186, and enhanced PID 92451 at 768 / 115,661. None had produced a terminal certificate. Continue these processes; use the new binary only for a subsequent replay after a current run terminates, so the computation is not duplicated.

## Lean bridge from a strict two-wing pose to the ordered contacts

`ConnectedCore.lean` now formalizes the compactness-and-separation argument used by the connected-core proof. In a compact Hausdorff core, if no connected component meets both closed wing contacts, clopen neighborhoods of components and two finite subcovers produce a clopen separator. Extending it by the two disjoint wings would separate the connected body. `compact_connected_core_component_meets_wings` checks this implication for a closed connected body decomposed into the two wings and a compact core; the wings need only be nonempty.

The K4 specialization `compact_connected_body_has_k4_ordered_core_contacts` instantiates the decomposition with the exact closed corridor regions. If the compact connected body is contained in their union and has strict protrusions in both exterior arms, it yields points in
$$
\{0\}\times[0,1]\times[0,1]
\quad\text{and}\quad
[0,1]\times[5,6]\times\{1\},
$$
and proves they lie in the same connected component of the core. `continuous_k4_passage_boundary_has_ordered_contacts` then handles a sequence of such strict poses converging to a boundary time: for a continuous motion of one compact material body, compact subsequences of the two material points and closedness of the wall windows give both limiting contacts at that same boundary pose. It also proves every body point remains in the closed K4 corridor at the limit. The theorem makes no continuous-selection assumption for the contact points.

Lean replay: `lake env lean results/orourke-3d-sofa/upper/ConnectedCore.lean` exits 0; source SHA-256 is `d6f25adb7ad2b6bffcc595f8c4e8a14689e8d69296b7d565829facb44c66d89b`. The fixed-pose theorem `continuous_k4_strict_pose_has_ordered_contacts` now returns the contact points in one connected component of the world core; the sequential boundary theorem proves their closed limits and corridor containment. This closes the topological existence step for a strict two-wing pose and its boundary limit. The full passage must still force a pose or sequence satisfying these inputs, and the entrance-square material-coordinate bounds must still be composed with the low-polar rotation before the source `WallRanges`/sphere inequalities become unconditional.

At 19:13 (+0500), all three full next-polar-band processes were still live and had no terminal certificate: primary PID 34655 was at 3,072 tilts / 579,778 placements, alternate PID 34654 at 2,560 / 490,003, and Cauchy-enhanced PID 92451 at 1,536 / 254,594. They use binaries built before the 773/1000 orientation guard and remain in progress. The global K4 volume interval is unchanged.

At 19:17 (+0500), a direct process poll confirmed all three remain CPU-active. Their counters were unchanged from 19:13 and no terminal certificate had appeared; no process was restarted.

At 19:26 (+0500), the same PIDs remained CPU-active. Primary PID 34655 advanced to 3,328 tilts / 647,048 placements, alternate PID 34654 remained at 2,560 / 490,003, and enhanced PID 92451 advanced to 1,792 / 304,667. The live calculations still use binaries built before the 773/1000 cutoff and have not emitted certificates.

## Composed Lean certificate for a strict K4 pose

`ConnectedChordBridge.lean` joins the compact connected-core result with the interval theorem in `WingAperture.lean`. `connected_k4_strict_pose_polar_chord_certificate` assumes that the fixed material body is in its entrance unit square, that the current pose is the affine low-polar map of those material coordinates, and that the pose has strict protrusions in both K4 arms. It also takes the exact interval-containment, unit-axis, positive-weight, and positive tilt-sum hypotheses used by `polar_chord_box`. It then obtains the actual ordered wall contacts from the connected-core theorem, derives their world displacement from the affine map, and proves both the exact C++ `WallRanges` contract and $u+p<773/1000$ for that same contact pair.

Lean replay exits 0 for `lake env lean results/orourke-3d-sofa/upper/ConnectedChordBridge.lean`. Source SHA-256: `8880af69ff5dd0ee42cee64bc5bf36f7f77a118d8ec17a2fe414d3c850701782`. To replay from a checkout without generated module objects:

~~~sh
mkdir -p .lake/build/lib/lean
lake env lean -o .lake/build/lib/lean/ConnectedCore.olean results/orourke-3d-sofa/upper/ConnectedCore.lean
lake env lean -o .lake/build/lib/lean/WingAperture.olean results/orourke-3d-sofa/upper/WingAperture.lean
lake env lean results/orourke-3d-sofa/upper/ConnectedChordBridge.lean
~~~

This closes the static geometry-to-interval-source link under the fixed entrance-square and low-polar rigid-pose hypotheses. Deriving those hypotheses from the full passage's forced pose remains open; no unconditional volume cap follows from this theorem alone. The long full-band processes are still live on the pre-guard binaries. At 19:56 (+0500), primary PID 34655 was at 3,584 tilts / 709,700 placements, alternate PID 34654 at 2,816 / 557,673, and enhanced PID 92451 at 2,048 / 358,573; none had emitted a terminal certificate.

At 20:05 (+0500), the three same processes remained CPU-active. Primary PID 34655 and alternate PID 34654 had unchanged counters; enhanced PID 92451 advanced to 2,304 tilts / 417,273 placements. No terminal certificate had appeared.

At 20:09 (+0500), all three PIDs were still CPU-active and no terminal certificate had appeared. The logged counters remained primary 3,584 / 709,700, alternate 3,072 / 635,385, enhanced 2,304 / 417,273; no process was restarted.

## Closed-cover label lemma for the forced polar bisector

`PolarLabel.lean` formalizes the topological label-pasting step from `BRIDGE_ROLL.md`. The theorem `continuous_polar_column_hits_square_bisector` takes a closed cover of the whole time interval by the lower-slab times, upper-slab times, and simultaneous-wing times. It assumes continuous slab labels, agreement on overlaps, and opposite endpoint labels. On the simultaneous-wing set it defines the dominant-coordinate label of the projected polar column. If the column never has equal absolute coordinates, its two squared coordinates have a strict continuous order, making this label continuous. The generic closed-cover theorem then pastes the three labels over the entire interval, and the intermediate value theorem contradicts the different endpoint labels. Therefore some simultaneous-wing time has a polar bisector.

Lean replay: `lake env lean results/orourke-3d-sofa/upper/PolarLabel.lean` exits 0; SHA-256 `46351896217e3e0bc4cc84080c4aeb00810da7354b685f14bf35fd21c6114107`. The new lemma isolates the continuous-label argument. The volume-dependent geometry must still prove the slab labels, their overlap agreement, and their endpoint values for every eligible passage.

At 20:31 (+0500), full-band PIDs 34655, 34654, and 92451 remained CPU-active without terminal certificates. Primary advanced to 3,840 tilts / 789,741 placements, alternate remained at 3,072 / 635,385, and enhanced advanced to 2,560 / 466,367. These runs still use binaries built before the 773/1000 cutoff.

## Exact determinant margins for polar-label preservation

`PolarLabel.lean` now checks three quantitative pieces of the path-label argument. For a unit vector $(a,b)$ and positive diagonal stretch with eigenvalues $k,1$, `positive_diagonal_stretch_sine_sq_bound` proves
$$
\sin^2\angle(v,Sv)\le\left(\frac{1-k}{1+k}\right)^2\le\frac1{64}\qquad(k\ge7/9).
$$
`unit_directions_opposite_axes_cross_bound` proves that unit vectors with opposite dominant square axes, when one lies within ratio $2/5$ of its nearest axis, have squared determinant at least $9/58$. `dominant_square_axis_preserved_of_small_cross` combines the strict rational gap $1/64<9/58$ and proves their dominant-axis labels agree. `planar_orthogonal_factor_preserves_cross_sq` checks determinant-squared invariance under the orthogonal factor of the polar decomposition.

The same file proves `continuous_polar_column_hits_square_bisector`: on a closed cover of the entire time interval by the two full-slab sets and the simultaneous-wing set, continuous slab labels that agree with the polar dominant-axis label on overlaps cannot have different endpoint labels unless the polar column reaches a square bisector. Lean replay `lake env lean results/orourke-3d-sofa/upper/PolarLabel.lean` exits 0; source SHA-256 `46351896217e3e0bc4cc84080c4aeb00810da7354b685f14bf35fd21c6114107`.

This formalizes the directional margin and closed-cover pasting steps. The K4 trajectory proof must still derive the actual slab-sector bounds and label agreements from its volume assumptions, then connect the forced bisector to the composed wall-contact certificate. It adds no unconditional volume cap.

At 21:10 (+0500), all three long full-band processes remained CPU-active and had no terminal certificate: primary PID 34655 was at 4,096 tilts / 877,376 placements, alternate PID 34654 at 3,328 / 725,783, and enhanced PID 92451 at 3,072 / 581,406. They continue using binaries built before the 773/1000 cutoff.

At 21:19 (+0500), those same PIDs remained CPU-active; the counters had not advanced and no terminal certificate had appeared. No process was restarted.

## Projected slab normals at a two-slab overlap

The planar normals obtained by projecting two orthogonal world slab normals into the material transverse plane are generally **not** orthogonal. In a material frame, write their three-dimensional rows as
$$
r_x=(a,x_1,y_1),\qquad r_z=(b,x_2,y_2).
$$
At an overlap of the two containing slabs, the compatible-pitch bounds give $|a|,|b|\le4/25$. Orthogonality gives $x_1x_2+y_1y_2=-ab$, while the squared lengths of the transverse projections are $1-a^2$ and $1-b^2$. Therefore their normalized inner product has absolute value at most
$$
\frac{(4/25)^2}{1-(4/25)^2}=\frac{16}{609}.
$$

If two nonzero transverse projections both have the same dominant material coordinate and their minor-to-major ratio is at most $r$, the absolute normalized inner product is at least $(1-r^2)/(1+r^2)$. For $r=91/100$ this is $1719/18281>16/609$. Thus at an overlap the two slab normals must have opposite dominant material axes. This is the needed discrete-label agreement after applying the existing convention that swaps the $x$-slab label to the perpendicular polar axis. The argument keeps the nonzero longitudinal row components and is stronger than the $2/5$ sector threshold used by the separate global-inclination lemma.

`PolarLabel.lean` now proves the cross-multiplied unnormalized sector inequality and `small_pitch_spatial_rows_projected_sector_labels_opposite` for this exact $4/25$ pitch and $91/100$ sector range. `longitudinal_horizontal_components_sq_le` separately derives the $32/81$ aggregate horizontal bound from a vertical component of at least $7/9$; `orthogonal_spatial_rows_projected_square_sector_labels_opposite` gives the corresponding narrower $2/5$-sector result. Lean replay `lake env lean results/orourke-3d-sofa/upper/PolarLabel.lean` exits 0; source SHA-256 `a62225407cd476fb2e48c238ff197f8533101c3a78f81ceba1b90e3e52c62849`.

This closes the row-projection algebra at an overlap, under the already established compatible-slab pitch and sector hypotheses. It does not establish those hypotheses for every relevant overlap, the endpoint labels, or the closed-cover passage argument; no unconditional K4 volume bound follows from this lemma alone.

## Conditional geometric inputs for the closed-cover labels

The remaining local label hypotheses of `continuous_polar_column_hits_square_bisector` now have direct Lean implications. For a containing slab, put $p=|d_i|$, $e=|d_j|$, and let $k$ be the vertical component of the material longitudinal axis. Under
$$
0\le p\le4/25,\qquad e\ge0,\qquad e^2\le1-k^2,\qquad k\ge43/50,
$$
the exact tangent of the positive polar stretch column to its polar column is
$$
t=\frac{pe}{1+k-p^2}.
$$
The Lean proof bounds $e\le13/25$ and $1+k-p^2\ge1+43/50-(4/25)^2$, then checks $t<9/191$. Since
$$
\frac{9}{191}=\frac{1-91/100}{1+91/100},
$$
the tangent is strictly inside the angular margin of a sector with minor-to-major ratio $91/100$. `dominant_square_axis_preserved_of_tangent_margin` proves the same strict dominant-axis label for the stretched normal and polar column, including exclusion of a diagonal tie. `containing_slab_polar_column_sector_label_matches` packages this for the actual stretch column, assuming the containing normal lies in that sector. This supplies the conditional $A\cap H$ and $C\cap H$ agreements.

At $A\cap C$, `small_pitch_spatial_rows_projected_sector_labels_opposite` handles the two orthogonal three-dimensional rows and their non-orthogonal transverse projections. `perpendicular_and_parallel_square_labels_agree` translates opposite row axes into the convention used by the polar label, and `small_pitch_spatial_rows_overlap_labels_agree` packages the resulting $A\cap C$ equality under the two pitch and sector bounds. The earlier `closed_cover_labels_cannot_switch` theorem then applies once the passage supplies the closed cover, continuous pose-dependent directions, these sector/pitch bounds at every required overlap, and the opposite endpoint labels.

Lean replay: `lake env lean results/orourke-3d-sofa/upper/PolarLabel.lean` exits 0 without warnings; source SHA-256 `035443833a892c97867144d309a0021e9245a5d50a8296ef7f1cb6e18b773c97`. The new tangent identity is algebraic and exact. These conditional implications do not yet derive the volume-dependent hypotheses from an arbitrary K4 passage or force the endpoint labels, and they add no global volume bound.

## Restarted full next-polar-band integrations

The prior full-band PIDs disappeared with their logs ending at partial counters and no terminal certificate. At 21:45 (+0500) I rebuilt the current C++ verifier from `one_slab_gap.cpp` SHA-256 `e6064a28ce56e43203dff482a8d5333bab7a25360fc2aff922a02c54466bab4e`, `polar_interval.hpp` SHA-256 `a655bdf500c0acaf5f1b98b8716e37ee9065a4dd188e30e6aedcfe61a0782c42`, and `polar_moments.hpp` SHA-256 `d7c53e3fc0734b07e3fe08059d7bdcc8e8427ee25edd705e38f6525b8b08cb2b`. The resulting binary SHA-256 is `ab0efd030fb117238ff8ea0826eee0e158ebf1b059439678a2fb5869a62a8457`; it includes the `773/1000` ordered-chord orientation guard.

The primary and alternate current-source runs use `--low-polar --wing-volume --next-polar-band` (plus `--alternate` for the second run). At 22:20 (+0500), PIDs 17909 and 19075 were still CPU-active. Their current logs are `sofa-polar-band-current-20261204-primary.log` and `sofa-polar-band-current-20261204-alternate.log` in BB thread storage. The last counters remain 256 tilt boxes / 34,856 placement boxes and 256 / 27,652, respectively; neither has a terminal cap. This remains exploratory full-band computation, not a certified bound.

At 22:24 (+0500), the same PIDs were CPU-active. The primary remained at 256 tilt boxes / 34,856 placement boxes; the alternate advanced to 512 / 71,871. No terminal cap has appeared.

## Formal one-slab transition alternative

`compact_discrete_label_change_has_gap` now proves directly that a continuous label taking only $0$ and $1$ on a closed subset $F\subset[0,1]$, with opposite endpoint values, has an open complementary interval $(a,b)$ whose endpoints lie in $F$ and have different labels. The proof takes the first compact set of label-$1$ times and the last label-$0$ time before it; the intervening interval contains no point of $F$.

If such an interval is covered by two closed, disjoint slab-time sets, `open_interval_in_one_closed_slab` proves it lies entirely in one slab. `closed_slab_contains_gap_endpoints` then puts both endpoint poses in that same slab. The packaged theorem `compact_label_change_forces_single_slab_transition` applies this to $F$ containing the bridge times and slab-overlap times: under a closed-cover hypothesis and the conditional overlap-label equalities proved above, it produces two poses in one slab with different material-axis labels. This is the formal topological content of event 3 in [BRIDGE_ROLL.md](BRIDGE_ROLL.md#what-can-replace-a-strict-two-wing-bisector), which can feed its full-interval swept-tail argument.

Replay: `lake env lean results/orourke-3d-sofa/upper/PolarLabel.lean` exits 0 without warnings. Current source SHA-256 is `c877a2eaec6fc1b28b102cedcc88495c82e6dfe721391a4aabec77b54dc63c51`. The event theorem still takes the passage-level closed sets, cover, and label-agreement hypotheses as inputs. It does not supply their volume-dependent bounds, certify the swept-tail integration, or improve the global K4 volume interval.

At 22:38 (+0500), the restarted full-band runs remained CPU-active without a terminal cap. Primary PID 17909 stayed at 256 tilt boxes / 34,856 placement boxes; alternate PID 19075 advanced to 512 / 81,982.

## Exact sector sweep on the one-slab interval

Once event 3 supplies a full-slab interval whose endpoint projected normals lie in opposite `4/5` axis sectors, `continuous_square_direction_realizes_sector_ratio` proves that **every** projective ratio $r\in[4/5,5/4]$ occurs on that interval. It applies IVT to the single continuous scalar $g_r(t)=z(t)^2-r^2x(t)^2$: the x-sector endpoint has $g_r\le0$, and the y-sector endpoint has $g_r\ge0$. At a zero, the projected direction has precisely the requested squared-coordinate ratio. Nonvanishing of the projected normal is carried to the selected time. This proves the full sector sweep for arbitrary backtracking without choosing an angle lift or sampling frames, and directly supplies the all-directions input to the swept-tail inequality in `BRIDGE_ROLL.md`.

The theorem is conditional on an actual continuous projected normal over the one-slab interval and the two endpoint `4/5` sector bounds. It does not perform the swept-tail volume integration or yield an unconditional K4 cap. Replay `lake env lean results/orourke-3d-sofa/upper/PolarLabel.lean` exits 0 without warnings; current source SHA-256 `15ff83931fa838b139f2877bb7c235c617f4eda21e99de907d628f4c73da9028`.

At 22:44 (+0500), the restarted current-source processes remained CPU-active. Primary PID 17909 stayed at 256 tilts / 34,856 placements; alternate PID 19075 advanced to 768 / 115,661. Neither has emitted a terminal certificate.

## Pasted no-bisector branch and swept-strip directions

`pasted_polar_labels_force_slab_transition` now assembles the conditional event-3 branch. It takes continuous labels on $(A\cap C)\cup\{0\}$ and $(A\cap C)\cup\{1\}$, a continuous polar label on $H$, the overlap equalities, endpoint values, and the closed-cover condition. It constructs the closed label set
$$
F=((A\cap C)\cup\{0\})\cup((A\cap C)\cup\{1\})\cup H,
$$
then proves that different endpoint labels force a same-slab interval whose endpoint slab labels differ. The theorem includes the derivation of polar-label continuity from a continuous projected column that avoids the diagonal throughout $H$. Its remaining geometric inputs are precisely the slab-local label continuity and overlap equalities stated above.

`continuous_square_direction_realizes_sector_ratio` is now stated on an arbitrary closed interval $[a,b]$. Given endpoint ratios at most $4/5$ on opposite dominant axes, it realizes every projective ratio $r\in[4/5,5/4]$ by IVT on $z(t)^2-r^2x(t)^2$. The Lean theorem `sector_transition_rational_ratios_in_band` checks that the C++ directions $(253,204)$, $(55,48)$, $(72,65)$, $(21,20)$ and their exchanges all lie in this ratio band. The exact C++ checker also iterates both signs; thus the finite strip directions are represented on the continuous slab interval, subject to the stated square-symmetry normalization. This links the event-3 path to the finite swept-strip cover without using a few sampled frames.

Lean replay `lake env lean results/orourke-3d-sofa/upper/PolarLabel.lean` exits 0 without warnings; current source SHA-256 `ca29ccd7357c04bc9912c5a6d0221e1f7a52d66bed9f719fff50cd7022d5562d`. The finite C++ orientation/placement cover and swept-tail volume calculation remain separate checks; this does not improve the global bound until the checker terminates and the passage-level hypotheses are established.

The independent `--sector-transition` checker is still running. At 23:20 (+0500), its child `polygon` process was active inside `check_absolute_slabs` / `slab_absolute::certify`; the last emitted counter was 393,216 slab boxes with 77,540 absolute-slab calls. It has no terminal cap yet. The full-band primary and alternate runs remained active at 1,024 / 163,559 and 1,024 / 166,081 tilt/placement boxes, respectively; neither has a terminal certificate.

## Continuous-label premises from the trajectory itself

`continuous_polar_dominant_label_of_no_bisector` exports the local fact that a continuous projected column avoiding equal squared coordinates has a continuous dominant-axis label. `pasted_polar_labels_force_slab_transition` now takes the continuous projected column and the no-diagonal hypothesis directly; it derives that polar-label continuity internally, pastes the polar and slab labels, and forces event 3 under the stated endpoint, cover, and overlap assumptions. This removes the need to supply a preconstructed continuous polar label as an extra premise.

The sector-ratio IVT theorem is formulated for arbitrary intervals $[a,b]$, so it applies directly to the slab gap returned by event 3. Current Lean replay `lake env lean results/orourke-3d-sofa/upper/PolarLabel.lean` exits 0 without warnings; source SHA-256 `38f7589f25018aa00de149a52ff8d5e39314c293e9909c40fb0f647f3e768b19`. The event still requires passage-level sector/pitch estimates and the local slab-label equalities; no global volume cap has been added.

At 23:27 (+0500), the full-band primary and alternate runs remained CPU-active at 1,280 / 208,382 and 1,024 / 166,081 tilt/placement boxes. The independent sector-transition polygon remained CPU-active in absolute-slab integration with no terminal cap.

## Same material fibre through a moving two-window gap

I independently replayed `lake env lean results/orourke-3d-sofa/upper/SectionSpan.lean`; it exits 0. SHA-256 is `fb0f0fe173256a553f086b798850bca93c5bbcffed765d5e8c2c95ce135acfbb`, and the reported axioms for `separated_window_cover` are only `propext`, `Classical.choice`, and `Quot.sound`.

The theorem `no_window_switch` proves that one fixed material point cannot move from the left window to the right window while remaining in their disjoint union over a continuous interval: its position would cross the moving continuous midpoint separator. `separated_window_cover` applies this to an entire (possibly disconnected) material line section. If it contains two fixed endpoints separated by more than $D$, remains inside the outer interval at every time, and its two window lengths sum to at most $D$, every point of that same section must lie in the right window initially or the left window finally. These are full-interval results and support the common-tail premise used by the swept-strip integral. They do not themselves supply such a long fiber for every station or validate the later aggregate volume integration.

## Endpoint-ratio window for both transition orientations

`continuous_square_direction_realizes_ratio_window` and its reverse cover both orders of dominant-axis change. For endpoint minor-to-major ratios $r_0,r_1$, any target slope $r$ satisfying $r_0\le r$ and $rr_1\le1$ is attained somewhere on the complete continuous interval. The reverse theorem changes the scalar sign so that its endpoint values again bracket zero. This is the endpoint-dependent version needed when a one-slab interval reaches a high-ratio boundary before or after its bisector.

For the gated event, the geometry in `BRIDGE_ROLL.md` gives endpoint deviations with tangents at least $19/1981$ on both sides and at least $39/2461$ on one side. The exact identities
$$
\frac{1-19/1981}{1+19/1981}=\frac{981}{1000},\qquad
\frac{1-39/2461}{1+39/2461}=\frac{1211}{1250}
$$
give the endpoint ratio cutoffs. `gated_endpoint_tangent_ratio_cutoffs` verifies these conversions; `gated_transition_rational_ratios_in_windows` checks the C++ gated directions $696/697$, $7760/7809$, $10335/10528$ and $555/572$ lie on the swept side of the corresponding cutoff. The C++ code also tests both signs and coordinate exchanges.

Lean replay `lake env lean results/orourke-3d-sofa/upper/PolarLabel.lean` exits 0 without warnings; current source SHA-256 `64f21870b771f2b0ea79cb7f86ce5dc50f7c0ec3f9f4e9f4b0b9668d32935e64`. The gated endpoint bounds are still conditional geometric inputs. The independent exact volume checker has not produced a terminal cap.

At 23:51 (+0500), the current full-band runs remained active: primary PID 17909 was at 1,536 / 254,594 tilt/placement boxes and alternate PID 19075 at 1,280 / 218,679. The independent sector-transition checker remained active at 786,432 slab boxes / 186,319 absolute-slab calls, without a terminal cap.

At 23:54 (+0500), both full-band processes remained CPU-active. Primary PID 17909 remained at 1,536 / 254,594; alternate PID 19075 remained at 1,280 / 218,679. The independent sector-transition polygon remained CPU-active in absolute-slab integration; its counters were unchanged and no cap had been emitted.

## Replayed low-endpoint swept-tail certificate

The independent command `python3 -u results/orourke-3d-sofa/upper/poses/swept_slab_check.py --sector-transition` has now exited 0. Its exact primary cover reports **1,155,194 slab boxes**, with absolute-slab placement checks closing 272,418 boxes, and cap
$$
\frac{23199999948}{10^{10}}<\frac{58}{25}.
$$
The run used the low-endpoint branch: the two ends of the full-slab direction change have projected ratios at most $4/5$. The continuous ratio IVT in `PolarLabel.lean` proves that the C++ transition-strip directions are actually attained somewhere on the whole interval. `SectionSpan.separated_window_cover` supplies the separate same-fiber/no-switch implication under its window and span hypotheses.

Replay source hashes: `swept_slab_check.py` `c46aef3be80eff794408936633d149067981b441927e011d9797420e7eb7b4ce`, `joint_turns.py` `1162e5ac5b9a95c9ee05afe911fdc91b28f9b5156e251e1e78ac3f26776bc674`, `bisector_polygon.cpp` `84ea9e7d5e726918716075aace7e0948e523516c5071aa6445898db909993ff2`. `PolarLabel.lean` passes with SHA-256 `1c1b22a175f0f784c41cda5b9cb3ec26e7eb729fbe88dab4ad9ba855fb04ed19`. This is a conditional event-3 volume cap, not a global K4 upper bound or a value of the supremum.

The alternate `--gated-slab-transition` checker is still running and has not emitted a terminal cap. At 21:01 (+0500) on 2026-12-05, full-band primary/alternate processes 17909/19075 remained CPU-active at 3,328 / 646,562 and 2,816 / 562,667 tilt/placement boxes, respectively.

## Replayed high-ratio gated swept-tail certificate

The primary `python3 -u results/orourke-3d-sofa/upper/poses/swept_slab_check.py --gated-slab-transition` run has now exited 0. It covered **2,276,274 slab boxes**, with absolute-slab placements closing 557,238 boxes, and returned cap
$$
\frac{23199999996}{10^{10}}<\frac{58}{25}.
$$
This branch assumes both full-slab transition endpoints satisfy the high-ratio pitch gate; it is conditional on the endpoint-pair arc bounds proved in `BRIDGE_ROLL.md`. The finite direction list is now linked to the continuous ratio-window lemmas in `PolarLabel.lean`; the existing exact endpoint-margin argument supplies the required arcs.

The independent alternate gated partition remains active. At 21:10 (+0500) it had reached 262,144 slab boxes / 51,177 absolute-slab checks. The one-sided `--sector-half-transition` run was also active at 262,144 / 27,363. Neither has a terminal cap in its current log yet.

## Tangent margins produce a continuous gated arc

`minor_major_ratio_le_of_bisector_tangent` proves the exact implication
$$
m\le\frac{x-y}{x+y},\quad 0\le y\le x
\quad\Longrightarrow\quad
\frac yx\le\frac{1-m}{1+m}.
$$
The pair `continuous_tangent_endpoint_to_bisector_sweeps_ratio_window` and `continuous_bisector_to_tangent_endpoint_sweeps_ratio_window` composes that conversion with the IVT ratio window. Given an endpoint tangent margin $m$ and a bisector endpoint on either temporal side, every ratio from $(1-m)/(1+m)$ through one is attained on the entire connecting interval, with the direction nonzero there. This is the algebraic continuous-path bridge for the high-ratio gated arcs; the geometric tangent-margin hypotheses still come from the endpoint-pair argument in `BRIDGE_ROLL.md`.

Lean replay `lake env lean results/orourke-3d-sofa/upper/PolarLabel.lean` exits 0 without warnings; current source SHA-256 `1c1b22a175f0f784c41cda5b9cb3ec26e7eb729fbe88dab4ad9ba855fb04ed19`. The independent sector-transition checker and both full-band runs remain active; none has produced a terminal volume certificate.

## Tangent margins converted to endpoint ratios

`minor_major_ratio_le_of_bisector_tangent` now proves the exact algebraic conversion used by the gated-slab branch. For nonnegative components $0\le y\le x$ and $m\ge0$, a tangent margin $m\le(x-y)/(x+y)$ implies
$$
\frac yx\le\frac{1-m}{1+m}.
$$
Together with `gated_endpoint_tangent_ratio_cutoffs` and the ratio-window IVT theorems, this connects the arc margins $19/1981$ and $39/2461$ to the endpoint ratio windows needed for the gated rational directions. The proof is conditional on the geometric tangent margins established in `BRIDGE_ROLL.md`.

Lean replay `lake env lean results/orourke-3d-sofa/upper/PolarLabel.lean` exits 0; source SHA-256 `3560fc5f350153cc7bc247d7d553fa5894a1bc15ca457468575808979d0084a4`.

At 00:03 (+0500) on 2026-12-05, the `--sector-transition` checker remained CPU-active at 917,504 slab boxes / 212,136 absolute-slab calls, without a terminal result. The primary and alternate full-band runs were active at 1,536 / 254,594 and 1,280 / 218,679 tilt/placement boxes.

At 00:05 (+0500), the same three calculations were still live. The `--sector-transition` child remained in absolute-slab integration with no new progress line or terminal cap; both full-band counters were unchanged in this poll.

At 21:03 (+0500), the low-endpoint `--sector-transition` process had completed with cap $23199999948/10^{10}$. The alternate gated run remained CPU-active at 2:33 elapsed with no terminal cap. The full-band primary/alternate logs had advanced to 3,328 / 646,562 and 2,816 / 562,667 tilt/placement boxes.

At 21:07 (+0500), the gated alternate checker (PID 68944, child polygon 70891) and the one-sided `--sector-half-transition` checker (PID 96379, child polygon 97572) were both CPU-active, each having emitted its first 131,072 slab-box progress line. Neither has a terminal cap. The full-band primary/alternate logs were at 3,328 / 646,562 and 2,816 / 562,667 tilt/placement boxes, with both PIDs still active.

## Event-3 label continuity from raw row paths

`continuous_row_paths_force_slab_transition` now accepts the continuous projected row maps for the two slab normals and the bridge polar column. It derives continuity of each dominant-axis label from the absence of square diagonals on its closed set, applies the perpendicular-label convention on the $x$ slab, and pastes the three labels. Under pointwise overlap agreement, opposite marked endpoint labels, and the route cover, it yields a one-slab interval with different endpoint labels. This no longer requires the user of the theorem to separately supply continuous Bool-valued slab labels; the pointwise geometric agreement conditions remain explicit and are discharged by the conditional pitch/sector lemmas when their hypotheses hold.

Lean replay `lake env lean results/orourke-3d-sofa/upper/PolarLabel.lean` exits 0 without warnings; source SHA-256 `5846db623730e1fb36ed3903e0d2dde837287b8299d71a416221d5e6326094f4`.

At 21:15 (+0500), the gated alternate advanced to 393,216 slab boxes / 77,933 absolute-slab checks; the one-sided checker advanced to 262,144 / 27,363. Both child polygons were CPU-active with no terminal cap. The two full-band processes remained active.

At 21:21 (+0500), full-band primary/alternate logs were at 3,584 / 713,467 and 2,816 / 562,667 tilt/placement boxes. The gated alternate had reached 393,216 / 77,933 and the one-sided check 524,288 / 85,495 slab/absolute-slab boxes. All four processes remained CPU-active without terminal caps.

At 21:24 (+0500), the gated alternate advanced to 524,288 / 124,392 absolute-slab checks and the one-sided checker to 524,288 / 85,495. Both C++ children and the two full-band processes remained CPU-active with no terminal certificate.

At 21:30 (+0500), the gated alternate advanced to 655,360 slab boxes / 149,847 absolute-slab checks and the one-sided checker to 655,360 / 124,795. Both remained CPU-active without caps. The full-band primary/alternate logs were at 3,584 / 713,467 and 2,816 / 562,667 tilt/placement boxes.

At 21:32 (+0500), the gated alternate remained CPU-active at 655,360 / 149,847, the one-sided checker advanced to 786,432 / 157,304, and the full-band primary/alternate logs advanced to 3,584 / 713,467 and 3,072 / 640,732. No new terminal caps were emitted.

At 21:37 (+0500), the gated alternate advanced to 786,432 slab boxes / 198,691 absolute-slab checks, and the one-sided checker to 786,432 / 157,304. Both remained CPU-active without caps. Full-band primary/alternate logs remained at 3,584 / 713,467 and 3,072 / 640,732 tilt/placement boxes.

At 21:35 (+0500), the gated alternate remained at 655,360 / 149,847 and the one-sided checker at 786,432 / 157,304. The full-band primary/alternate processes remained active at 3,584 / 713,467 and 3,072 / 640,732. No terminal cap has appeared in these runs.

## Resumed research checkpoint

At 21:45 (+0500) on 2026-12-05, all four retained computations were still live. The full next-polar-band primary and alternate runs had reached 3,840 / 793,720 and 3,072 / 640,732 tilt/placement boxes. The gated alternate swept-slab run had reached 917,504 / 238,945 slab/absolute-slab boxes, and the one-sided run 917,504 / 195,784. Their logs remain in the BB thread storage paths listed above; no run has a terminal certificate. Do not restart these computations while their PIDs remain alive.

At 21:50 (+0500), the two full-band counters were unchanged and both PIDs remained CPU-active inside the current orientation boxes. The gated alternate advanced to 1,048,576 / 270,028 slab/absolute-slab boxes; the one-sided run advanced to 1,048,576 / 234,689. No terminal certificate has appeared.

The full-band executables match the current source snapshot: `one_slab_gap.cpp` SHA-256 `e6064a28ce56e43203dff482a8d5333bab7a25360fc2aff922a02c54466bab4e`, `polar_interval.hpp` SHA-256 `a655bdf500c0acaf5f1b98b8716e37ee9065a4dd188e30e6aedcfe61a0782c42`, and `polar_moments.hpp` SHA-256 `d7c53e3fc0734b07e3fe08059d7bdcc8e8427ee25edd705e38f6525b8b08cb2b`. `lake env lean results/orourke-3d-sofa/upper/PolarBandSweep.lean` was independently replayed and exited 0; source SHA-256 `b201e4c58e08b1e93118e86306d57ee72a97c5fac4b76efcc4b9bc4d88256e98`. This Lean file checks the pitch partition, clamping and stated rational comparisons; it does not certify either live C++ placement integration.

Also replayed `lake env lean results/orourke-3d-sofa/Motion.lean` (exit 0, existing unused-variable warnings only; SHA-256 `e24a8ef756bc6839cd3aa836e0d6dc6f0438c16197adb94c99893403fd4793cf`), `lake env lean results/orourke-3d-sofa/upper/PolarLabel.lean` (exit 0 without warnings; SHA-256 `5846db623730e1fb36ed3903e0d2dde837287b8299d71a416221d5e6326094f4`), and `lake env lean results/orourke-3d-sofa/upper/WingAperture.lean` (exit 0 without warnings; SHA-256 `af8b2843d96689b1ef7088ec9e55e089a0835b0c9e18c6e7445b1895ca2ccab2`). These establish the named whole-segment quaternion, transfer, triangle-fill, continuous-label, ratio-window, and exact wing/section inequality lemmas under their stated hypotheses. They do not formalize the finite carve count or the live volume integrals.

The proven global interval remains `33074844023/17179869184 ≤ V*(K4) ≤ 2329/1000`. Even a successful full-band cap at its current trial would be a conditional upper-bound improvement, not an exact value. Next: keep polling these same runs; for each terminal result, replay the matching binary and audit the remaining passage-level hypotheses before updating any global bound.

## No-floor two-contact replay

The no-floor variant changes only the upper endpoint of `all_placements.level`: from `level_radius` to `scale+level_radius`. Thus it uses the interval forced by the ordered lower and upper wall contacts and does not assume any material point at `z=0`. On the fixed residual box `u=[329667,329751]/10^6`, `p=[297500,297617]/10^6` in the clipped vertical band, meshes 32, 53 and 71 give exact outward volume caps `2319929/10^6` (867 placements), `2319955/10^6` (673), and `2319853/10^6` (615); all are below `58/25`. Full details and commands are in [`NO_FLOOR_SUPPORT.md`](NO_FLOOR_SUPPORT.md).

`lake env lean results/orourke-3d-sofa/upper/NoFloorSupport.lean` exits 0 without warnings; source SHA-256 `48c6ddd1e42af7373dfd848eb99de0463b17ef3b518cba95c70d48bf040a738e`. It proves the two-contact equations from one affine low-polar pose, the real placement bounds, widened integer interval containment, all three cap comparisons with `58/25`, and retention through the generated support/no-floor strip pruning under their interval-enclosure hypotheses. The no-floor C++ source SHA-256 is `774ade9f0f923d0aa41bd12fc83001e6d497d995afe1869fddb7f5023ba5fd5a`; a diff against the current `one_slab_gap.cpp` shows only the documented level-endpoint change and its comment. The mesh-32 full-band variant changes the tight-width mesh only; source SHA-256 `1ad66396e1ea8733a07296211d8ea998502826e51eafe56e799f59ef5fa6466c`.

`ConnectedNoFloorSupport.lean` now composes that no-floor box with the actual connected-core wall contacts and the `WallRanges` certificate under the low-polar pose hypotheses. It returns a placement for the same ordered contact pair without requiring a third point at `z=0`. The full file exits 0 without warnings; source SHA-256 `0a4b6f9704ecbecb850ff04d92627bf10e7fba1306703f3bcf859a2ff52946fc`.

A full-band no-floor primary is running as PID `33637` / BB session `8574`, command `--low-polar --wing-volume --next-polar-band`; at 22:45 (+0500) it reached 768 tilts / 115,661 placement boxes. The mesh-32 full-band primary is PID `73041`; at 22:45 it was CPU-active 4:26 after launch without its first 256-tilt progress line. Its log is `sofa-polar-band-no-floor-mesh32-20261205-primary.log`. Neither has a terminal cap. The original and mesh-32 no-floor binaries have SHA-256 `e8ad2a4088704ea20602fecaa5d7d71cde3b494486b09278dfa2544e2b51e088` and `bd25425e446314ddece17926b34c481ed10f6fcb9d77b76e1d3fa0417ee0a22b`. These conditional computations do not change the proven global K4 interval.

At 22:17 (+0500), the retained standard full-band primary remained at 3,840 / 793,720; its alternate advanced to 3,328 / 737,577 tilt/placement boxes. The gated swept-slab alternate reached 1,572,864 / 441,689 slab/absolute-slab boxes, and the one-sided swept-slab run reached 1,703,936 / 394,138. All corresponding PIDs were CPU-active and no terminal certificate had appeared.

At 22:36 (+0500), no-floor PID `33637` remained CPU-active at 512 / 81,982. A one-second stack sample placed it in `cover_placements` → `Integrator::cap` → `Integrator::missing_sphere_section`; this is active interval integration, not an idle or lost process. The sample is `sofa-no-floor-sample-20261205.txt` in thread storage. No cap has appeared.

## No-floor mesh-32 and exact-division replays

The residual orientation box also closes with transverse mesh 32: `Clear volume cap 2125546/1000000, 867 placements, volume cap 2319929/1000000`. Lean checks this exact rational comparison alongside meshes 53 and 71. A fast fixed-point variant keeps the same outward rounding, but uses native 64-bit quotient/remainder when its 128-bit numerator is proven by a runtime range guard to fit `int64_t`, falling back to the original 128-bit operation otherwise. `FastInterval.lean` proves the truncation corrections equal floor/ceiling division for positive denominators and that guarded `Int64` narrowing is exact; it replays without warnings at source SHA-256 `0d7b5640f40ad37cdbd5391f28b93dbcab0b0efbd3fee14d9f7da9d2364a1628`. On the residual box, the fast binary returned the same `2.319929` cap in 2.4 seconds.

Four full no-floor band runs are live. At 23:51 (+0500): PID `33637` (base mesh) is at 1,792 / 304,667; PID `73041` (mesh 32) at 2,048 / 389,559; PID `10669` (mesh 32 with fast division) at 3,840 / 901,395; and fast alternate PID `77327` at 2,816 / 634,615. Logs are `sofa-polar-band-no-floor-20261205-primary.log`, `sofa-polar-band-no-floor-mesh32-20261205-primary.log`, `sofa-polar-band-no-floor-fast-20261205-primary.log`, and `sofa-polar-band-no-floor-fast-20261205-alternate.log`. No full-band certificate has been emitted.

## No-floor fast sphere-skip checkpoint (6 December 2026)

The early-out in `Integrator::missing_sphere_section` is Lean-checked in `FastSphereSkip.lean`: if the rounded-up sphere-radius square is no larger than the rounded-down lower bound `k^2*(x^2+z^2)`, the additional axial square proves that the sphere misses every point in the offset rectangle. The wrapper accounts for the `min_abs`, interval-square, and directed-rounding operations. `FastInterval.lean` separately proves the guarded 64-bit division path used by this C++ variant. Both Lean files replay with exit 0; the full source hashes and argument are recorded in [NO_FLOOR_SUPPORT.md](NO_FLOOR_SUPPORT.md#fast-sphere-distance-precheck).

The residual mesh-32 replay is unchanged at clear cap `2125546/1000000`, 867 placement boxes, and total cap `2319929/1000000`. A full-band alternate run using the added early-out is active as PID `2640` / BB session `69274`, command `--low-polar --wing-volume --next-polar-band --alternate`. At 00:21 (+0500) it had covered 768 polar tilts / 126,300 placement boxes. The four retained base, mesh-32, fast, and fast-alternate runs were also active at 2,048/358,573; 2,816/571,589; 4,608/1,516,259; and 3,584/1,120,890 tilt/placement boxes, respectively. Their individual logs, plus the fast-skip log, are in BB thread storage. None has emitted a terminal certificate.

This is a verified computational optimization and a conditional cover of one polar band. It does not close the remaining global passage cases or the matching lower-bound gap; the proven global interval remains `33074844023/17179869184 <= V*(K4) <= 2329/1000`.

At 02:39 (+0500) on 6 December the five live runs were at the following tilt/placement counts: base `33637` 3,328/646,562; mesh-32 `73041` 4,352/1,296,532; fast primary `10669` 7,424/4,150,027; fast alternate `77327` 6,400/3,738,684; fast-skip alternate `2640` 5,888/3,283,687. None had emitted a terminal certificate.


# Using both ends of the tube with one horizontal contact line

Assume hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement)
with $\kappa_1=k\ne0$, $\kappa_2=0$. Use the original body and trace,
the [four types of contact](SWITCH_TORQUE.md#the-full-moment-equations)
and the [inverse heights and moduli](HEIGHT_WINDOWS.md). In particular
$v=t+ac=t+O(t^3)$, $d=c+kt$, $e=a$ and $|d|+|e|=O(t^2)$.
No condition is needed on $kD$, on the contacts at the ends or on
inward directions at either threshold.

**Theorem.** Put
$$
 x_*=(2\sqrt6-3)/5,\qquad \theta_*=(1+x_*)/(2+x_*).
$$
For fixed $0<c_1<c_2$ and $\eta>0$, the base area of the second
free graph at differentiability points with
$$
              c_1T\le |v|\le c_2T,\qquad \Delta_2\ge\eta v^2     \tag{1}
$$
is at most $C T^{1+\theta_*}$. In particular, for small $s>0$,
$$
 \begin{aligned}
 L_2(s)&\le C s^{\theta_*/2},& \omega_2(s)&\le C s^{\theta_*/(2+\theta_*)},\\
 L_1(s)&\le C s^{(1+\theta_*)/(2+\theta_*)},& \omega_1(s)&\le C s^{x_*}.
 \end{aligned}                                                    \tag{2}
$$
If $k>0$ or some bottom point has $x>0$, the area bound improves
to $CT^2\omega_1(CT)$. In that case the exponents for $L_1,L_2$
can both be taken to be $1/\sqrt2$, and those for $\omega_1,\omega_2$
to be $\sqrt2-1$.

There is a separate estimate when **both** margins are large. For the
[common packet law with restricted endpoints](END_PRESSURE.md) write
$I$ for the local packets satisfying (1) and $\Delta_1\ge\eta t^2$.
Then
$$
        \int_I (t_Z+t_L)\,d\mu\le C T^{2+2\theta_*},\qquad
        \int_I t_X\,d\mu\le C T^{4+2\theta_*}.                  \tag{3}
$$
These are bounds on the respective contributions to surface area.
A single first plane need not determine the second margin.

## Boxes at the ends

Use that same probability throughout. Reversing an ordered full pair
when necessary preserves the sum of its two endpoint measures. For
any packet family in a fixed enlargement of the band, still with
$\Delta_2\ge c_0 T^2$, the
[free graph projection](HEIGHT_CHARGE.md#how-much-area-the-other-row-can-supply)
gives
$$
                \int t_X\,d\mu\le CTW,\qquad W=\omega_1(C_1T)
$$
for a fixed sufficiently large $C_1$. Use $\sigma=\operatorname{sign}v$,
which is also the sign of $t$. Constants in estimates may depend on the
fixed band and margin. We will use the two ends of the enclosing
square tube at the switch.

First consider packets with $t_U>0$. The
[upper comparison](FLAT_CHARGE.md#a-bound-with-one-tilt-sign) gives
$t_L=0$, $t_Z\le CT^2 t_U$ and mean $1-z_m\le CT^2$ over their top
witnesses $m$. Indeed $e>0$, the second row is not full and
$0\le -Z_y=U_z\le CT^2 t_U-c\sum_U w(1-z_m)$, including when $t_Z=0$.
At least half the upper mass in each such packet therefore has
$1-z_m\le C'T^2$. The two probes of $\Psi_2$ at $\pm T$ give
$|x_m-\alpha_2|\le CT$. If these witnesses occur arbitrarily close
to the switch, compactness gives $(\alpha_2,H,1)\in B$. Otherwise
there are no such packets at small scales. Comparing the height
maximum to this point, with
$$
 n_y=(kt+O(T^2),1+O(T^2),O(T^2)),
$$
gives $H-y_m\le CT^2$ for the indicated half. The
[box estimate](END_PRESSURE.md) with sides $CT,CT^2,CT^2$ gives
$$
             \int t_U\,d\mu\le CT^3,\qquad
             \int_{t_U>0}t_Z\,d\mu\le CT^5 .                    \tag{4}
$$
Also the mean of $|x_m-\alpha_2|$ over **all** these upper witnesses
within a packet is $O(T)$ by the same support probes and the mean
bound for $1-z_m$.

Suppose for now that $\omega_1(s)\le A s^x$ for small $s$, where
$A\ge1$ and $1/3\le x\le x_*$. Write $\theta=(1+x)/(2+x)$. The
[low profile estimate](FLAT_MODULUS.md#a-packet-estimate-without-a-first-gap)
$\Psi_1(\pm s)\le C s^2\omega_1(Cs)$ is independent of $kD$.
It follows by bounding the derivative of the integrated low profile
using the first free box. At a bottom witness $m$ with $x_m\le R$,
probe these supports at $s=R^{1/(2+x)}$. Then
$$
 |q_1(m)|\le CA R^\theta .
$$
When $p_0=(0,0,\alpha_1)\in B$, comparison of the minimum of $n_y$
with $p_0$ gives
$$
 (n_y)_x x_m+((n_y)_y+k(n_y)_z)y_m+(n_y)_z q_1(m)\le0 .         \tag{5}
$$
Thus $y_m\le C(TR+T^2)$, using boundedness of $q_1$.
For $T^2\le R\le C_2 T$ with any fixed $C_2$ the endpoints are in
one box about $p_0$ with side lengths $O(R),O(R),O(A R^\theta)$.
To keep the box inside the required neighborhood independently of $A$,
intersect the last interval with a small fixed interval about $\alpha_1$.
This contains all these points for sufficiently small $T$ by compactness
and the first inner line. Consequently
$$
          \int\sum_{L,\ x_m\le R}w\,d\mu\le C A R^{1+\theta}.   \tag{6}
$$

## Two direct applications

When $t_U=0$ the second height sign and $Z_y=L_z$ give
$t_Z\le C t_L$. If the minimizers of $\sigma kx$ on the bottom
all have $x>0$, use $t_Z\le CT t_X$ from the
[one-sided estimate](FLAT_CHARGE.md#a-bound-with-one-tilt-sign)
to get $CT^2 W$ after integration. Otherwise the minimizers consist
of $p_0$ alone. All bottom witnesses then tend to $p_0$ by
[end selection](END_CORRECTION.md#selecting-the-ends), and
$L_z=(-k+o(1))t_L$ gives $t_L\le C t_Z$ as well.

If $\sigma k>0$ in this last case, (5) implies
$x_m\le CT|q_1(m)|$ and $y_m\le CT^2 |q_1(m)|$. At a large fixed
multiple $K T$ the two probes give
$K T|q_1(m)|\le x_m+C_K T^2 W$, increasing $C_1$ if necessary.
Absorb $x_m$ to obtain
$$
  |q_1(m)|\le CTW,\qquad x_m\le CT^2 W,\qquad y_m\le CT^3W.
$$
The box estimate gives $\int t_L\,d\mu\le CT^3 W^2$ on these packets.
Together with (4) this proves the stronger $CT^2 W$ area bound on
this sign. The only sign left for the general estimate is
$\sigma k<0$ with **all** bottom points at $x=0$. This requires
$k<0$ by [the reversed outer contact test](FLAT_CHARGE.md#a-bound-with-one-tilt-sign).

For (3), on either sign, the
[second margin alternative](FLAT_CHARGE.md#a-gap-in-the-possible-margins)
forces $t_L,t_Z>0$, $t_U=0$, $p_0\in B$ and $t_X\le CT^2t_L$.
The mean of $x_m$ over lower witnesses is $O(T^2)$ there, so at least
half the mass lies in (6) with $R=K T^2$ for a fixed large $K$.
This proves (3) with $A$ in the constant and $\theta$ in place of
$\theta_*$. In particular, if the additional first margin holds on
an entire band, the second graph area there is $O(A T^{2+2\theta})$.

## The sign selecting the whole bottom

Suppose $\sigma k<0$ and the bottom is $\{p_0\}$. On the original
trace take the [cutoff in the first slope](FLAT_SIGNED.md#selecting-the-packets)
$0\le\chi(t)\le1$, supported on an enlarged band with
$\Delta_2\ge c_0T^2$, equal to one in (1) on the chosen sign, of
Lipschitz constant $C/T$. No first margin is imposed. Use the signed
moments $M_i$ of type $i$, summing $\sigma n\cdot(P\times(a-b))$
with the packet weights, where $P=(0,1,k)$ in material coordinates.
The four moments sum to zero. Put $B_L=\sum_L w x_m$.

The exact [lower moment](FLAT_PARALLEL.md#the-lower-moment) gives
$$
            M_L\ge c B_L-CT^2 t_L .                             \tag{7}
$$
Indeed its coefficient $-\sigma J$ tends to $-\sigma k>0$ and
$s=O(T)$ in that formula. We have $x_m+s q_1(m)\ge x_m/2-CT^2$
by the probes at $\pm K T$ with $K$ fixed large. At a lower gate
point $a'$ weak failure gives $-x_{a'}-t q_1(a')\ge-CT^2$, so the
same probes give $x_{a'}=O(T^2)$ and $q_1(a')=O(T)$.
For the other two types we only need
$$
                  |M_Z|\le CT t_Z,\qquad |M_U|\le CT t_U .       \tag{8}
$$
For $Z$ both abscissae are $\alpha_2+O(T)$ by the support probes,
and $n=(v,-e,-1)/j$. For $U$ the mean absolute first difference is
$O(T)$ by (4) and the same probes at the gate. At zero the corresponding
moments are, up to sign, the first difference and $k$ times that
difference. Perturbing the normals costs $O(T)$ on bounded sets.

Retain the signed first moment. Equations (4) through (6) in
[the first graph integral](FLAT_SIGNED.md#keeping-the-first-moment-signed)
give
$$
 M_X+R_X\ge-CTW t_X-CT^2 t_Z,\qquad
                   \left|\int\chi R_X\,d\mu\right|\le CT^2 W^2. \tag{9}
$$
For clarity, $R_X$ is the sum of $\sigma(F'(t)-q_1(o))/w_x$ with
the first weights, clipped to $f_1-F^*<C T^2 W$, where
$F(t)=\sqrt{1+(1+k^2)t^2}-1$. The proof of these two inequalities
uses neither $kD=1$ nor absence of $U$. Where $\Delta_1>2\Psi_1(t)$
the common first height gap and $X_z=-Z_x$ give $t_X\le CT t_Z$.
Elsewhere $\Delta_1+|d|\le CT^2 W$ and the clipped residual is
$O(TW)$ per unit weight. The integral uses just the projection on the
first graph with cutoff $\chi(t)$ and the clipped primitive on each
horizontal line. This is why no restriction on the height type can
be made before taking that integral.

Write $L_*=\int\chi t_L\,d\mu$ and $Z_*=\int\chi t_Z\,d\mu$.
Combining (4), (7)–(9), the first projection bound and $W\ge T$ gives
$$
  Z_*\le C L_*+CT^5,\qquad
  \int\chi B_L\,d\mu\le C(T^2W^2+T L_*).
$$
Split the lower witnesses at $R=K T$. Apply (6) below the cutoff and
divide the last estimate by $R$ above it. Thus
$$
          L_*\le C_K A T^{1+\theta}+(C/K)(T W^2+L_*).
$$
Fix $K$ large and absorb. The initial bound $W\le C T^{1/3}$ follows
from $L_1(s)\le C\sqrt s$ and the
[inverse height comparison](HEIGHT_WINDOWS.md#comparing-opposite-heights-at-a-prescribed-slope)
at $s=T^{2/3}$. Since $\theta\le2/3$, we get $Z_*\le CA T^{1+\theta}$.
The same bound follows on the other signs from the stronger estimates
above. Projection on the second graph proves the asserted area bound
with this exponent, since the second slopes and margin are determined
at differentiability points.

## Iterating without an end condition

A [short interval of heights](HEIGHT_WINDOWS.md#short-intervals-of-the-height-variable)
of length $w$ with $S/2<p_{2,\pm}\le S$ supplies area at least
$c S w^2$ in (1) at scale $S$ with a fixed band and margin. Hence
$w\le C\sqrt A S^{\theta/2}$. Summing over dyadic $S\le P$, applying
the inverse height comparison at $P=s^{2/(2+\theta)}$ and then the
[first row bound](FLAT_ROW.md) gives successively
$$
 \begin{aligned}
 L_2(P)&\le C\sqrt A P^{\theta/2},& \omega_2(s)&\le C\sqrt A s^{\theta/(2+\theta)},\\
 L_1(P)&\le C A^{1/4}P^{(1+\theta)/(2+\theta)},&
 \omega_1(s)&\le C A^{1/4}s^{(3+2x)/(8+5x)} .
 \end{aligned}
$$
Use the inverse height comparison once more at $P=s^{(2+\theta)/(3+2\theta)}$
for the last inequality. The constants and a common small domain can be
fixed independently of $x$ and $A$ as in the
[modulus iteration](FLAT_MODULUS.md#iterating-the-exponents).
In (6) the probes are within the original domain on a smaller fixed
interval, uniformly in $x$. Take $A$ large enough for the initial
exponent $1/3$ and $C A^{1/4}\le A$. The increasing update
$x\mapsto(3+2x)/(8+5x)$ has fixed point $x_*$ and its iterates from
$1/3$ increase to it. Passing to the limit proves (1)–(3).

If both signs have the stronger bound, we have $L_2(P)^2\le CP\omega_1(CP)$
by the same dyadic argument. Together with its first row counterpart
this updates a common modulus exponent $x$ to $(1+x)/(3+x)$, with
factor $C\sqrt A$. The starting exponent $1/3$ holds in both rows by
boundedness of both moduli and the inverse height comparison. The same
uniform iteration gives the stated fixed point $\sqrt2-1$.

[FlatEnds.lean](FlatEnds.lean) checks finite comparisons in the box,
moment and mass arguments and the two exponent updates. The contact
law, limiting geometry and integration are written arguments. These
power bounds do not exclude the switch.

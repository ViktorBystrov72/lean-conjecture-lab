# The common direction when the height product is one

Use hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement)
with $\kappa_1=k\ne0$, $\kappa_2=0$, and the notation of
[the bottom extremum](FLAT_EXTREME.md). Assume $kD=1$. Write
$K=|k|$, $\epsilon=\operatorname{sign}k$. The vector
$P=(0,1,k)$ on the first inner line is now parallel to the
second difference $(0,D,1)$ from the outer singleton to the
selected inner extreme. Taking moments about $P$ accounts for
cancellations that a bound on each coordinate separately misses.

## Statement

Fix a slope sign $\sigma$, constants $0<a<b<B_0$ and a first gap
$$
  \Phi_1(\sigma x)\le\gamma_1 x^2/4\quad(r\le x\le B_0 T),
  \qquad r=o(T),\qquad T\downarrow0.
$$
Use $u=\sigma v\in[aT,bT]$. Consider the packets in the **second**
case of [the margin alternative](FLAT_CHARGE.md#a-gap-in-the-possible-margins)
in this band. Put
$$
 \rho=r\omega_2(C_*r),\qquad
 E=T^p+\rho/T+L_{2,-\epsilon}(C_0 T),\qquad
 p=\begin{cases}2&\sigma k>0,\\1&\sigma k<0.\end{cases}           \tag{1}
$$
The constants $C_*,C_0$ are fixed sufficiently large. The functions
are the [singleton modulus and inverse heights](HEIGHT_WINDOWS.md).
For each of these packets, using its second transverse weights
normalized to sum one, one has
$$
 \frac{A_2}{T^2}+\overline{\frac{1-X_2(o)}{T^2}
      +\frac{|q_2(o)|}{T}+|Y_2(o)-Y_{02}|}\le C E .              \tag{2}
$$
Consequently $L_{2,\epsilon}(cT)\le CE$ if even one such packet
exists, with $c>0$ fixed sufficiently small. With the common law
$\mu$ the entire family $I$ above satisfies
$$
         \int_I t_Z\,d\mu\le C T E^2,\qquad
         \int_I t_X\,d\mu\le C T^3 E^2 .                         \tag{3}
$$
These are bounds on projected weights. No uniform lower bound on
the weight of any individual contact in the packet is imposed.
A [comparison without the first gap](FLAT_MODULUS.md) gives a
weaker area estimate under just a lower bound on the second margin.

## Projection about the first line

We have $v=t+O(T^3)$, $d=c+kt>0$, $e=a_{\rm row}$, $ke>0$,
$t_U=0$, $t_L\asymp t_Z>0$, and $t_X\le CT^2t_Z$. These follow
from the margin alternative since $\Delta_1\ge c_*T^2$. The full
second row gives $\Delta_2\ge eD=|e|/K$, while
$\Delta_2\le\sqrt{1+u^2+e^2}-1\le(1/2+o(1))u^2$.
In particular
$$
           c_* u^2\le |e|\le (3/4)K u^2.                       \tag{4}
$$
For the lower bound use the inner equality, $\Psi_2=o(u^2)$
and $\Delta_2\ge(1/2-o(1))u^2$.

For a difference $w$ in the material frame, the scalar moment in
question is $n\cdot(P\times w)$, with $n$ the material normal.
These moments sum with the packet weights to zero by rotation
invariance of [moment balance](SWITCH_TORQUE.md#the-full-moment-equations).
In each second transverse pair write $o,b'$ for outer and inner,
$$
 Q=\sigma q_2,\qquad l=\epsilon(Y_2(o)-Y_{02}),\qquad
 B'=\epsilon(Y_2(b')-Y_{02}+D),\qquad f=1-X_2(o),\qquad X'=X_2(b').
$$
For $w=o-b'$ we have $w_z-kw_y=f+X'+K(l-B')$. Since
$P\times w=(w_z-kw_y,kw_x,-w_x)$, the moment for
$n=(v,-e,-1)/j$, multiplied by $\sigma j$, is exactly
$$
   (1-ke)(Q(o)-Q(b'))+u(f+X'+K(l-B')),\qquad
               j=\sqrt{1+v^2+e^2}.                            \tag{5}
$$
The inner equality gives
$$
       -X'-uQ(b')=\Delta_2-eD+|e|B'\le\Psi_2(v)\le C\rho u
$$
by [the opposite support bound](CURVATURE_CUTS.md). Thus
$B'\le C\rho/u$ and $Q(b')\le-|e|B'/u$. By (4),
$$
 (1-ke)Q(b')+KuB'\le (Ku-(1-ke)|e|/u)B'\le C\rho .             \tag{6}
$$
The multiplier is positive, so this also covers $B'<0$ with
no absolute bound of order $\rho/u$ on $B'$.

An $X$ moment for $n=(1,c,t)/w_x$ is
$(q_1(o)-q_1(b')+(kc-t)(x_o-x_{b'}))/w_x$, reusing the endpoint
letters in this row. It is $O(T)$ by
[the two support probes](FLAT_ROW.md#how-much-weight-can-reach-the-first-outer-graph).
Here $w_x$ in the denominator is the length of the unnormalized
row. Thus the total contribution is $O(T^3)t_Z$.

## The lower moment

Write $m,a'$ for the bottom and gate points of a lower pair. Put
$\nu=(n_y)_x$, $J=k(n_y)_y-(n_y)_z$ and $s=\nu/J=t+O(T^2)$.
For $n=-n_y$ the lower moment multiplied by $\sigma$ is
$$
    -\sigma J\left[x_m+s q_1(m)-x_{a'}-s q_1(a')\right].         \tag{7}
$$
The [lower weight estimate](FLAT_ROW.md#two-refinements-for-the-height-pairs)
gives mean $x_m=O(T^2)$, mean $|q_1(m)|=o(T)$, and the same
bounds individually for gate points. Thus (7) has mean bounded
below by $-CT^2$, sufficient for $p=1$.

For $\sigma k>0$ the factor $\sigma J$ is positive. At the
bottom corner $(0,0,\alpha_1)$ compare current heights to get
$$
   \nu x_m+((n_y)_y+k(n_y)_z)y_m+(n_y)_z q_1(m)\le0.
$$
Here $\nu=kv+O(T^2)>0$, the coefficient of $y_m$ is positive,
and $(n_y)_z=kt^2-e+O(T^3)$. By (4) this last coefficient has
the sign of $k$, and
$$
  0<\frac{(n_y)_z}{\nu s}=1-\frac{e}{kt^2}+O(T)<1 .
$$
It follows that $s q_1(m)\le0$ and $x_m+s q_1(m)\le0$.

At a gate point $x_{a'}+s q_1(a')\ge-\Psi_1(s)$. We need the
small factor in this support bound. On the first gap the integrated
low profile $B_1$ is affine by (3), (4) of
[the low profile estimates](SMALL_MARGIN.md#the-two-profiles).
Indeed $B_1(x)\le |K_1|\Psi_1(\sigma x)=o(x^2)$ on its interval
of free low heights $K_1$, whereas $W_1(x)\ge c x^2$ there.
The [translation estimate](SINGLE_OUTER.md#a-centered-width-estimate-without-a-global-inward-hypothesis)
with full slopes up to $2r$ gives $N_1(r)=B'_{1,+}(r)\le Cr\omega_1(Cr)$.
As in [the estimate retaining the height factor](ORDERED_PRESSURE.md#keeping-the-small-factor-in-the-opposite-support),
the losses project into $|q_1|\le Cr$, $1-X_1\le Cr^2$ at the
first singleton. This step uses only the first free low interval,
the isolated first outer point and the row bounds. Since $\sigma s$
lies inside the gap and $B_1(0)=0$, convexity gives
$$
  \Psi_1(s)\le C B_1(\sigma s)\le CT N_1(r)\le CT r\omega_1(Cr).
$$
By [the height estimate](HEIGHT_WINDOWS.md#comparing-opposite-heights-at-a-prescribed-slope)
with prescribed slope $T$ and (1) of [the first row bound](FLAT_ROW.md),
$$
  r\omega_1(Cr)\le C(r\sqrt T+r^2/T)\le C'(T^2+\rho/T).
$$
Here $2r\sqrt T\le T^2+r^2/T$ and $\rho\ge r^2$ for $C_*\ge1$.
Thus (7) is bounded below by $-C(T^3+\rho)$ when $\sigma k>0$.
The corner used here is forced by the second alternative.

## Charging the opposite height

Multiply the moment equation by $\sigma j$, use (5) through (7),
and discard the nonnegative $u(f+X')$. Since $t_L\le C t_Z$,
$$
             \overline{(1-ke)Q(o)+Ku l}\le C(\rho+T^{p+1}).
$$
The outer equality gives $uQ(o)=f+A_2-|e|l$. Put
$H_o=(f+A_2)/u^2\ge0$. Dividing by $u$ and using (4),
$$
        \overline{(1-ke)H_o+\lambda l}\le C(T^p+\rho/T),\qquad
   \lambda=K-(1-ke)|e|/u^2\in[K/4,K].                           \tag{8}
$$
To control the negative part $l_-=\max(-l,0)$ take
$L=L_{2,-\epsilon}(C_0T)$. Choose a differentiability height
between $L$ and $2L$ on that side of the second axis. As in
[the opposite height comparison](HEIGHT_WINDOWS.md#comparing-opposite-heights-at-a-prescribed-slope),
a realizing plane with an inner endpoint has vertical slope of
magnitude $D_0>(C_0T)^2$, intercept at most $2LD_0$, and horizontal
slope of magnitude at most $C\sqrt{D_0}$. Test it at each second
outer endpoint. For $l<0$ divide by $D_0$ to obtain
$$
 l_-\le 2L+\frac{f}{C_0^2T^2}+\frac{C|Q(o)|}{C_0T}
      \le 2L+\frac{C'}{C_0}(H_o+|l|).
$$
This holds also for $l\ge0$. The last step uses the outer equality,
(4) and $u\asymp T$, with $C'$ independent of $C_0\ge1$. Since
$1-ke\ge1/2$, the integrand on the left of (8) is at least
$\min(1/2,K/4)(H_o+|l|)-2K l_-$. Fix $C_0$ large enough to absorb
the last error after averaging. This proves (2), using once more
$|Q(o)|/T\le C(H_o+|l|)$.

On the other height side put $L_+=L_{2,\epsilon}(cT)$. The plane
of the given packet and the integral of the axis derivative give
$$
       |e|L_+-A_2\le f_2(0,\epsilon L_+)\le (cT)^2 L_+.
$$
Choose $c$ so that $c^2T^2\le |e|/2$ by (4). This proves
$L_+\le CE$ whenever the family is nonempty.

For each packet at least half the second transverse weight is in
$|Q(o)|\le CTE$, $|l|\le CE$ by (2) and Markov's inequality,
with a common enlarged constant. This rectangle lies in the free
box for small $T$. Integrate with the common law and apply the
[outer projection identity](HEIGHT_CHARGE.md#how-much-area-the-other-row-can-supply)
to the part of the weight in the rectangle. The normal factor is
bounded below there. The result is $\int_I t_Z\,d\mu\le CTE^2$.
The packet bound $t_X\le CT^2t_Z$ gives the other half of (3).

[FlatParallel.lean](FlatParallel.lean) checks the finite projections,
sign comparisons, support bound algebra, absorption and weight
estimates. The profile estimates and the measure argument are
written proofs.

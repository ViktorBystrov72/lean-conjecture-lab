# A restriction from the bottom extremum

Use hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement)
with $\kappa_1=k\ne0$, $\kappa_2=0$. Define $D$ as in
[the force on the horizontal row](FLAT_CHARGE.md). Thus $D$ is the
signed difference of the second outer height $Y_{02}$ and the
minimum inner height for $k>0$, or the maximum for $k<0$.
Put $b=kD>0$.

**Theorem.** If any material point at $y=H$ has $x\ne\alpha_2$,
then $b\le1$. In particular, in the second possibility of
[the alignment test](FLAT_FLUX.md), when the first possibility
fails, the two required bottom contacts must also satisfy this
restriction on the opposite row.

## A one-sided estimate without a first margin

Consider balanced packets tending to the switch with $h=|t|>0$,
$v=t+ac=t+O(h^3)$, $e=a$, and $d=c+kt$. Use
[the world moment equations](SWITCH_TORQUE.md#the-full-moment-equations).
For any fixed $\eta>0$ take a sequence such that
$$
             \Delta_2\ge\eta v^2,\qquad t_Z>0,\qquad t_X=o(t_Z).
$$
There is no lower bound on $\Delta_1$. We claim
$$
  \frac{\Phi_2(v)}{v^2}-o(1) \le
          \frac{\sum_Z w q_2(o)}{v t_Z} \le 1-b+o(1).       \tag{1}
$$
Here and below $o$ denotes a second outer endpoint and $w$ the
weight of the corresponding branch. In particular $b\le1$ on
any such sequence.

By [the estimate with one tilt sign](FLAT_CHARGE.md#a-bound-with-one-tilt-sign)
we may assume $ke>0$, $t_U=0$, $t_L\ge c_* t_Z$, and
$L_z=(-k+o(1))t_L$. Indeed the upper weight case gives
$t_Z\le Ch t_X$ regardless of tilt. The lower case there only
requires $h t_X=o(t_Z)$ to force the mean bottom abscissa to
tend to zero. Consequently the bottom corner $p_0=(0,0,\alpha_1)$
is in $B$, and $t_L=O(t_Z)$ by $L_z=Z_y$. The second row is full
since the lower label occurs. Testing the extreme in $D$ and using
the inner equality at every second transverse pair gives
$$
      eD\le \Delta_2\le e(Y_{02}-Y_2(b'))+\Psi_2(v).
$$
Here $b'$ is its inner endpoint and $\Psi_2(v)=o(v^2)$.
Thus $|e|\asymp v^2$. Every limit of $b'$ is on the second inner
line, so $Y_{02}-Y_2(b')\to D$ for either sign of $e$. In current
coordinates $Z_y/t_Z\to-D$.

The lower pair may involve a bottom point that is not $p_0$.
For each such point $m$ use the minimizing property in the
**current** height direction $n_y$ to get
$$
   (n_y)_x x_m+(n_y)_y y_m+(n_y)_z(z_m-\alpha_1)\le0 .           \tag{2}
$$
The middle term is nonnegative and $(n_y)_z=O(h^2)$.
With bars denoting lower averages normalized by $t_L$, we have
$\overline{x_m}=o(1)$ and $\overline{|z_m-\alpha_1|}=o(1)$.
The latter follows by compactness, $y_m\to0$ and the line at
$x=0$. Since $(n_y)_x=kv+O(h^2)$, averaging (2) gives
$kv\,\overline{x_m}\le o(h^2)$. This upper bound also works
when $kv<0$.

For a lower gate point $a'$ we have $x_{a'}=O(h^2)$ and
$q_1(a')=o(h)$ by the two inner probes in
[the lower weight estimate](FLAT_ROW.md#two-refinements-for-the-height-pairs).
They use the weak failure of its companion and $|d|=O(h^2)$.
The current first projection of $m-a'$ is
$$
  \frac{x_m-x_{a'}+t(q_1(m)-q_1(a'))+d(y_m-y_{a'})}{w_x},
  \qquad w_x=\sqrt{1+c^2+t^2} .
$$
Since $\overline{|q_1(m)|}=o(1)$ this gives
$L_x/t_L=\overline{x_m}+o(h)$. Hence
$$
          \frac{k L_x}{v t_Z}\le o(1),\qquad
          X_z=-kL_x+O(h)t_X=-kL_x+o(h)t_Z .                    \tag{3}
$$
In the first inequality divide by $v^2$ after multiplying by
$kv$, using the bounded ratio $t_L/t_Z$. The second identity
uses $X_y=-L_x$ and (2) of the one-tilt estimate.

The exact projection (7) in [the margin alternative](FLAT_CHARGE.md#a-gap-in-the-possible-margins)
now gives, with $j=\sqrt{1+e^2+v^2}$,
$$
  \frac{\sum_Z w q_2(o)}{v t_Z}
   =\frac{1}{j}+\frac{(n_y)_x}{v}\frac{Z_y}{t_Z}
          +\frac{k L_x}{w_x v t_Z}+o(1)\le 1-b+o(1).
$$
Here $q_2(b')=o(h)$ at all second inner endpoints. On the other
hand $v q_2(o)=A_2+1-X_2(o)-e(Y_2(o)-Y_{02})\ge\Phi_2(v)-o(v^2)$
by convergence to the singleton. Divide by $v^2$ and average to
prove (1). At $b=1$ this also forces $\Phi_2(v)=o(v^2)$ and
$\sum_Z w |q_2(o)|=o(h)t_Z$, since each negative part of
$q_2(o)/v$ is uniformly $o(1)$.

## Applying the area comparison

Suppose $b>1$. By (1) and contradiction along a sequence, for
all close packets with $\Delta_2\ge\eta v^2$ and $v\ne0$ one has
$t_Z\le C_\eta t_X$. Thus on the free second graph the area at
these margins with $0<|v|\le KT$ is bounded by
$$
                         C T\omega_1(CT).                       \tag{4}
$$
Indeed project the outer endpoints of both rows under the
[common probability](HEIGHT_CHARGE.md#how-much-area-the-other-row-can-supply)
as in the proof of (3) of the one-tilt estimate. The first
endpoints are all in the same rectangle there. We have lost one
factor of $T$ compared to that estimate.

If some top point has $x\ne\alpha_2$, choose a sign with
$\Lambda_\sigma>0$ in [the signed integral](FLAT_FLUX.md#integrating-the-second-transverse-moment).
The second alternative of the margin calculation is impossible
on both signs by $b>1$. Thus (6) there holds for both tilts on
the chosen sign. These are exactly the inputs in the proof of
[the two-sided gap](FLAT_FLUX.md#from-a-single-slope-sign-to-a-gap-on-both-signs).
It gives (10) there. The maximum $T_*$ and the rectangle in
[the final comparison](FLAT_FLUX.md#a-contradiction-on-the-second-graph)
therefore exist with the same estimates, since the bound on $T_*$
uses only the exclusion of the second alternative. Now (4) yields
$$
     0<c T_* B_0'\le C T_*\omega_1(C T_*)\le C' T_* P m B_0'.
$$
Cancel the positive factors $T_*B_0'$ and let $P\to0$ to get a
contradiction. This proves the theorem. The endpoint case $b=1$
is not excluded by this comparison. In that case a
[projection about the common direction](FLAT_PARALLEL.md) gives
an estimate on the areas supplied in the second alternative.

[FlatExtreme.lean](FlatExtreme.lean) checks the signed comparisons
in (2) and (3), the moment identity, the squeeze in (1), and the
area cancellation. The geometric and limiting steps are written proofs.

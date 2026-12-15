# The force on the horizontal row

Use hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md#hypotheses-and-statement)
with $\kappa_1=k\ne0$ and $\kappa_2=0$ as in
[the one horizontal line calculation](FLAT_ROW.md). Use the original
labels. No threshold direction is assumed. Put
$$
 h=|t|,\qquad d=c+kt,\qquad e=a,\qquad v=t+ac=t+O(t^3).
$$
The quantities $X,Z,L,U$ are the weighted differences in the current
world frame of [the moment equations](SWITCH_TORQUE.md#the-full-moment-equations),
with weights $t_X,t_Z,t_L,t_U$. The coordinates of a material point
are in the switch frame. In particular $q_2=x-\alpha_2$. Write
$$
 m=\min_{B\cap\{z=1\}}Y_2,\qquad M'=\max_{B\cap\{z=1\}}Y_2,
 \qquad D=\begin{cases}Y_{02}-m&k>0,\\Y_{02}-M'&k<0.\end{cases}
$$
Thus $kD>0$. All asymptotic statements below are uniform for
balanced packets tending to the switch with $h>0$.

## A bound with one tilt sign

For every fixed $\eta>0$,
$$
       \Delta_2\ge\eta h^2,\qquad ke\le0
         \quad\Longrightarrow\quad t_Z\le C_\eta h t_X .       \tag{1}
$$
There is no condition on $\Delta_1$. We can drop $ke\le0$ on
any sign of $t$ on which $x>0$ at every minimizer of $ktx$ on
$B\cap\{y=0\}$, or if the first threshold is missing. In particular
we can drop it when $k>0$ and $t<0$. Indeed by applying the
[outer contact test](SINGLE_OUTER.md) in reversed coordinates,
$\max_{y=0} z\ge\alpha_1+k$. A bottom point with $x=0$ has
$z=\alpha_1$, so for $k>0$ some bottom point has $x>0$.

To prove (1) take packets with $t_Z>0$. At every second inner
endpoint $b$ we have
$$
             e(Y_{02}-Y_2(b))\ge\Delta_2-\Psi_2(v).
$$
Consequently $e\ne0$, and all the second transverse differences
have world height of sign $-\operatorname{sign}e$, uniformly
separated from zero. This uses $|e|\le C\Delta_2$ and the
convergence of all second outer points to the singleton.

If $t_U>0$, the upper gate forces $e\ge c\Delta_2>0$ by the same
inequality at a gate point with $Y_2\to1$. Fullness in row two
would give $\Delta_2+e(m-Y_{02})\ge0$, impossible by the gate
inequality and $m<1$. Hence $t_L=0$. The proof of
[the upper weight estimate](FLAT_ROW.md#two-refinements-for-the-height-pairs)
through $ch t_U\le |U_x|\le C t_X$ uses no first-row margin.
Indeed $c t_Z\le -Z_y=U_z\le Ch^2 t_U-c'\sum_U w X_2(m_U)$,
where $m_U$ is the top witness in a pair of weight $w$. Thus the
mean of $X_2(m_U)$ is $O(h^2)$ and the mean of $|q_2(m_U)|$ is
$o(h)$. The current first projection gives $U_x=(-kt+o(h))t_U$.
This proves (1) in this case for either tilt sign.

In the remaining case $Z_y=L_z$ requires $t_L\ge c t_Z>0$.
At all transverse pairs, $|q_i|\le Ch$ at either endpoint by
[the centered support comparisons](FLAT_ROW.md#how-much-weight-can-reach-the-first-outer-graph),
also for the first row. Subtract the line equations and use the
$O(h)$ change of frame to get
$$
 |X_z-kX_y|\le Ch t_X,\qquad |Z_x|\le Ch t_Z,\qquad
 |L_x|=|X_y|\le C h(t_X+t_Z).                                    \tag{2}
$$
Here $X_z=-Z_x$ and $U_x=0$. If (1) fails, take a sequence with
$h t_X=o(t_Z)$. Then $L_x=o(t_L)$. Every lower pair has first
component $x_{m_L}+o(1)$, where $m_L$ is the bottom point and
the gate point tends to $x=0,y=1$. Nonnegativity forces the mean
of $x_{m_L}$ to tend to zero. This is already impossible under
the stated separation of the [selected bottom points](END_CORRECTION.md#selecting-the-ends).
Otherwise the first line at heights zero and one gives
$L_z=(-k+o(1))t_L$ by compactness. Its sign is incompatible with
$Z_y=L_z$ when $ke<0$. This proves (1).

In the free second graph the base area with $0<|v|\le KT$,
$\Delta_2\ge\eta v^2$ and $ke\le0$ is therefore at most
$$
                     CT^2\omega_1(CT)=o(T^2).                    \tag{3}
$$
Use the [projected endpoint identity](HEIGHT_CHARGE.md#how-much-area-the-other-row-can-supply)
for one common packet law. Integrate (1) over the restricted packets.
Their first outer endpoints have $|q_1|\le CT$, $1-X_1\le CT^2$
and $|Y_1-Y_{01}|\le\omega_1(CT)$. At a differentiability point
of the second graph, $v,e,\Delta_2$ are determined by the graph.
One can also use the other alternatives to $ke\le0$ above,
restricting the slope sign accordingly. With $\epsilon=-\operatorname{sign}k$,
[the short height intervals](HEIGHT_WINDOWS.md#short-intervals-of-the-height-variable)
give
$$
                    L_{2,\epsilon}(P)^2\le CP\omega_1(CP).       \tag{4}
$$
Indeed a range $S/2<p_{2,\epsilon}\le S$ of length $w$ supplies
area at least $c S w^2$ at $|v|\asymp S$ with $\epsilon e>0$ and
$A_2=o(v^2)$. Apply (3) and sum the bounds for $w$ over
$S=2^{-j}P$. If the first bottom corner or threshold is missing,
(4) holds on both height signs.

## A gap in the possible margins

For fixed $\eta>0$, at any balanced rotation with
$\Delta_1\ge\eta h^2$ we have the following alternative, for a
fixed sufficiently large $C$ and all small nonzero $h$.

* Either $\Delta_2\le C\Psi_2(v)$,
* or $t_L,t_Z>0$, $t_U=0$, $d>0$, $ke>0$ and
  $$
      kD\le1,\qquad \Delta_2\ge ((kD)^2/2-o(1))v^2.             \tag{5}
  $$
  The second possibility requires the first threshold and the
  first bottom corner, with the latter minimizing $ktx$ at the
  bottom on this slope sign. It also requires
  $$
       \frac{t_X}{t_Z}=O(h^2),\qquad
       \frac{t_L}{t_Z}=D/k+o(1),\qquad
       \frac{\sum_Z w q_2(o)}{v t_Z}=1-kD+o(1),                 \tag{6}
  $$
  where $o$ denotes the outer point of each second transverse pair.

Here is a proof that also handles margins initially much smaller
than $h^2$. Take $C$ larger than the constant in (5) of
[the first-row estimate](FLAT_ROW.md#two-refinements-for-the-height-pairs)
and at least two. If $\Delta_2>C\Psi_2(v)$, that estimate excludes
$U$. Every present second transverse pair has a height gap of sign
$-\operatorname{sign}e$ bounded away from zero as above, since
$\Delta_2-\Psi_2(v)\ge\Delta_2/2$. If $t_L=0$, then $Z_y=X_y=0$
and the two transverse gaps force all weights zero. Thus $t_L>0$,
$d>0$ and the first row is not full. The proof of (4) in the
first-row estimate gives $t_X\le Ch^2t_L$, mean bottom abscissa
$O(h^2)$ and $L_z=(-k+o(1))t_L$. Since $Z_y=L_z$, we have
$t_Z>0$, $ke>0$ and $t_L\asymp t_Z$. The second row is full.

To determine the height limit, test the extreme used in $D$.
This gives $\Delta_2\ge eD$ and every second inner endpoint gives
$$
          e(Y_{02}-Y_2(b))\ge\Delta_2-\Psi_2(v).
$$
We first need a bound on the ratio $\Psi_2(v)/\Delta_2$.
Put $D_h=-Z_y/t_Z$. It has sign
$k$, with $c\le kD_h\le C'$. The exact change back to the
material first coordinate gives, writing $w_x=\sqrt{1+c^2+t^2}$
with $c$ here the frame coefficient, and $j=\sqrt{1+a^2+v^2}$,
$$
 \sum_Z w(q_2(o)-q_2(b))= Z_x/w_x+(n_y)_x Z_y+(v/j)t_Z .         \tag{7}
$$
The last term has positive sign because the third component of
each world difference is $-1$. Now $Z_x=-X_z=O(h^2)t_Z$,
$(n_y)_x=kt+O(h^2)$ and $q_2(b)=o(h)$. Hence the last ratio in
(6) is $1-kD_h+o(1)$.

Pass to any subsequence with $kD_h\to b_*>0$. At every outer
endpoint the centered affine expression at $v$ is
$\Phi_2(v)+o(v^2)$ by uniqueness and $|e|=O(v^2)$. Testing the
same endpoints at $\lambda v$ and averaging gives, for fixed real
$\lambda$,
$$
 \frac{\Phi_2(v)}{v^2}+(\lambda-1)(1-b_*)\le
                      \lambda^2/2+o(1).                         \tag{8}
$$
At $\lambda=0$ this gives $b_*\le1$. At $\lambda=1-b_*$ it
gives $\Delta_2/v^2\ge b_*^2/2-o(1)$. All limit values $b_*$
are bounded away from zero. Thus $\Delta_2\ge c' h^2$ uniformly
and $\Psi_2(v)=o(\Delta_2)$. Now the extreme test and inner
inequality above, with $|e|\asymp\Delta_2$, force $Y_{02}-Y_2(b)\to D$
since every limiting inner point lies on $z=1$. Consequently
$D_h\to D$ and $Z_y=L_z$ gives (5) and (6).

## Skipped slopes on the height axis

In particular suppose $P\downarrow0$, $r=o(P)$ and on **both**
signs one has $\Phi_1(s)\le\beta\gamma_1s^2$ for
$r\le|s|\le P$, for some fixed $0<\beta<1$. There are fixed
$K,\delta>0$ such that the inverse height $L_{2,-\operatorname{sign}k}$
is constant on $[Kr,\delta P]$. If $kD>1$, or if either first
corner needed in (5) is absent, both inverse heights are constant
on this interval.

Indeed a differentiability height $l$ on the indicated side of the
vertical axis gives a plane in a balanced packet with $|e|=p(l)^2$,
$A_2\le l|e|$ and $|v|\asymp p(l)$ by the
[axis argument](PAIRED_PLATEAU.md#excluding-derivative-values-in-the-second-graph).
If $p(l)$ lies in this interval then $l\to0$ by monotonicity,
$\Delta_2\sim v^2/2$ and $\Delta_1\ge\eta h^2$ for sufficiently
large $K$ and small $\delta$. Both alternatives above fail.
Integrating the indicator of the missing derivative interval gives
the assertion. The patches of [the first graph](FLAT_ROW.md#paired-patches)
supply such intervals with $P$ a small fixed multiple of their
slope scale. Indeed on each sign a plane has $\Phi_1(s)=o(P^2)$
at a slope comparable to that scale and larger than $P$. Use
monotonicity and take $r$ to be the larger of the two last crossings
of the stated level below $P$.

[FlatCharge.lean](FlatCharge.lean) checks the finite moment
comparisons, (7), the two probes of (8), their error bounds and
the extreme height comparison. The limiting and measure arguments
are written proofs.

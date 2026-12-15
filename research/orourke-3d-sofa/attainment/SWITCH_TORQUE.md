# Coupled support values at a balanced switch

Use the two material charts of [the varying-axis calculation](TILTED_ROWS.md).
Translate coordinates at the switch $p$ so both transverse ranges
are $[0,1]$ and the height range is $[0,H]$.
Suppose **both** rows meet the hypotheses of the
[isolated outer contact calculation](SINGLE_OUTER.md), including
strict high straddling, freeness and full poses of each slope sign.
The outer contacts are singletons with heights $Y_{0i}$ in the
respective charts. Let $m_i,M'_i$ be the extreme inner heights.
In particular $m_i<1<Y_{0i}<M'_i$. Use
$$
 \begin{aligned}
  (X_1,Y_1,Z_1)&=(x,y,z),& (X_2,Y_2,Z_2)&=(1-z,H-y,x),\\
  s_1&=t,&s_2&=v=t+ac,\qquad v=t+O(t^2),\\
  d_1&=c+\kappa_1t,&d_2&=a+\kappa_2v,\\
  \gamma_i&=(1+\kappa_i^2)/2,& \Delta_i&=F_i-A_i .
 \end{aligned}
$$
In particular $P_i(Y)=\Delta_i+d_i(Y-Y_{0i})$ in the notation of
[the oscillation theorem](OSCILLATING_SUPPORT.md). That theorem
and the two straddling high witnesses give, for a fixed $c_0>0$,
$$
 \Psi_i(s_i)=o(s_i^2),\quad
 \Delta_i=\gamma_i s_i^2-\Phi_i(s_i)+o(s_i^2)
             \ \ge\ c_0 |d_i| .                                  \tag{1}
$$
The inequality follows by testing $P_i\ge0$ at both witnesses,
which remain strictly high.

Suppose also that

* $B$ misses at least one of $\{x=0,y=0\}$ and $\{x=0,y=1\}$,
* $B$ misses $\{z=1,y=H\}$.

**Claim.** On both first-row packet sequences in (1) of
[the oscillation theorem](OSCILLATING_SUPPORT.md), the first
row is full eventually, and
$$
 \begin{aligned}
 \left(\frac{\Phi_1(t)}{\gamma_1 t^2},
       \frac{\Phi_2(v)}{\gamma_2 v^2}\right)&\longrightarrow (0,1),
           & d_2&=o(v^2),\\
 \frac{d_1}{t^2}&\longrightarrow
  \begin{cases}
    \gamma_1/(Y_{01}-m_1)&\text{on the positive tilt sequence},\\
    \gamma_1/(Y_{01}-M'_1)&\text{on the negative tilt sequence}.
  \end{cases}
 \end{aligned}                                                     \tag{2}
$$
Here the tilt sign refers to $d_1$, with no restriction on the
sign of $t$. If $B$ misses both $\{x=0,y=0\}$ and $\{z=1,y=H\}$,
the other row has the reversed statement with limit $(1,0)$.
The reversal is the proper isometry $(x,y,z)\mapsto(1-z,H-y,1-x)$.
It changes the sign convention for the last coordinate of the
new first chart. The unnormalized linear form and $d$ stay the
same up to an additive constant in the form and the change of
slope sign.

## The full moment equations

Use the packets of [the force distribution](FORCES.md).
In **current world coordinates** let $X,Z,L,U$ stand for the
sums of weighted differences $a-b$ with normals $e_x,-e_z,-e_y,e_y$
respectively. Orient a full width branch by putting the outer
point first, changing the signs of both normal and difference
if needed. Near $p$ the marked tests are absent. With $t_X,t_Z,t_L,t_U$
the masses of these types, the three moment equations are
$$
     Z_y=L_z-U_z,\qquad X_z=-Z_x,\qquad U_x=X_y+L_x .               \tag{3}
$$
In particular the lower height branch contributes to the first
as well as the third equation. These are exact identities even
if the current frame differs from the frame at $p$.

Take either of the stated first-row packet sequences, so $t_X>0$,
$A_1=o(t^2)$ and $|d_1|\asymp t^2$. By (4) in the oscillation
argument, for every active first-row transverse pair
$$
              d_1(Y_{01}-Y_1(b))\ge\gamma_1 t^2-o(t^2).           \tag{4}
$$
In this formula $Y_1$ uses the frame at $p$. All outer points
tend to the singleton. Thus in current coordinates each such
difference has $y$ component with sign $d_1$, separated from
zero uniformly. Write $c_1>0$ for a common lower bound, reduced
as needed below, and let $D_0$ bound the diameter.

If $d_1>0$, then $X_y\ge c_1 t_X$. Every active $L$ has
$b$ tending to the set $\{x=0,y=1\}$, because the companion
transverse inequality weakly fails and $a$ is at minimum height.
Here and in similar assertions convergence to a set means distance
tending to zero, and if the limiting set is empty there are no
such branches eventually. The first extra hypothesis gives
$L_x\ge c_1 t_L$ by separation at the bottom whenever this type
is present. By (3),
$$
                    D_0 t_U\ge U_x\ge c_1(t_X+t_L)>0 .
$$
Hence the upper label is present and the first row is full.

If $d_1<0$, the first row is already full. Any failed inner
inequality would have to be in the partial label and have
$Y_1(b)\le 1+O(|t|)$. There $P_1(Y_1(b))\ge\gamma_1 t^2/2$
for small $|t|$, contradicting (1). This reasoning also rules
out $L$ branches on this sequence.

In either case $P_1\ge0$ on $[m_1,M'_1]$ by fullness and
affinity. On the positive sequence it is at least
$d_1(1-m_1)/2$ near height one. Thus there can be no $L$
branch there either, by (1). A first-row transverse inner
endpoint satisfies $P_1(Y_1(b))\le\Psi_1(t)=o(t^2)$.
All such endpoints approach the inner face. Since $|d_1|\asymp t^2$,
their limiting heights must be $m_1$ on the positive sequence
and $M'_1$ on the negative one. This proves the tilt limits in
(2).

We can now use the first equation of (3) without the lower
height term. Since $U_x=X_y$, the upper height type is present
in both cases. Each of its $b$ endpoints approaches
$\{z=1,y=H-1\}$ and each $a$ approaches the top $y=H$. By the
second extra hypothesis $-U_z\ge c_1 t_U$. We have
$$
             D_0 t_U\ge c_1 t_X,\qquad
             D_0 t_Z\ge Z_y=-U_z\ge c_1 t_U>0 .                   \tag{5}
$$

## The two height witnesses for the other row

For each packet choose a positive-weight $U$ branch. Its companion
transverse branch weakly fails, so
$$
       P_2(Y_2(b))\le -X_2(b)-v q_2(b)\le\Psi_2(v)=o(v^2),
                \qquad Y_2(b)=1+o(1).
$$
Choose a positive-weight $Z$ branch with $a_y-b_y>0$ in current
coordinates, possible by (5). Its outer point approaches the
second singleton. Its inner point therefore has
$Y_2(b)\ge Y_{02}-o(1)$, and $P_2(Y_2(b))\le o(v^2)$ by the
same estimate, this time with a transverse equality.
If $d_2\le0$ use the first witness and $Y_{02}>1$. If $d_2>0$
use the second witness and $d_2=O(v^2)$. Both give
$\Delta_2=o(v^2)$, proving (2) by (1).

## Scope of the mass bounds

Even positive mass on every packet in a sequence admits a zero
limit. For instance, if $|X_z|\ge k|t|t_X$ and
$|Z_x|\le\eta |t|t_Z$ with $k>0$ fixed and $\eta\to0$, the
middle equation of (3) gives $k t_X\le\eta t_Z$, hence
$t_X\to0$. No impossibility follows from this estimate alone.
The result above imposes simultaneous restrictions on the two
profiles. To exclude alternating contact scales under the
additional threshold assumption, see the
[two-scale argument](NO_ISOLATED_PAIR.md) and the
[signed end test](END_CORRECTION.md).

[SwitchTorque.lean](SwitchTorque.lean) checks the moment equations,
the two mass implications and the estimate with $\eta$.
The limiting contact and geometric arguments are written proofs.

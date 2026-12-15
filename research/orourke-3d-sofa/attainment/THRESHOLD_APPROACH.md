# What must obstruct the change at one threshold

Choose [minimal material](LINE_DIRECTIONS.md#removing-a-terminal-segment).
Assume hypotheses 1 and 2 of [the gap estimate](GAP_AREA.md) on
its marked trace, with $\kappa_1\kappa_2\ne0$. In particular
this is still the setting of **two free singletons**, with
strict high straddling, free low points and both signs of
approach. Make **no** inward direction or end support assumption.

In the second row put
$$
   k=(X_2,Y_2,Z_2)=(0,1,u),\quad u=\alpha_2+\kappa_2,\qquad
   D=(0,1,\kappa_2)
$$
in the material chart. Thus $k=(u,H-1,1)$ in the physical frame
at $p$. For $\sigma=\pm1$ use
$$
 G(x,y,z)=\kappa_1 x+\kappa_2 z,\qquad
 \Lambda_\sigma=\max_{m\in B,\ y_m=H}\sigma(G(m)-G(k)).
$$

**Necessary conditions.** The point $k$ belongs to $B$.
At $k$ there is no direction strictly improving all active
branches. There is a sign $\sigma$ and a top point $m$ attaining
the maximum in $\Lambda_\sigma$ with $x_m\le u$. For that
choice one of the following must hold.

1. $\Lambda_\sigma=0$. In this case
   $x_m<u$, $z_m<1$ and $\kappa_1\kappa_2<0$.
2. A gate of a different rotation is tied at $k$, with
   opposite strict derivatives along $D$. Write it as
   $f\ge0$ or $g\ge0$, with $\nabla f\cdot D>0$.
   It is a limit of gates $f_j,g_j$ with
   $g_j(k)<0<f_j(k)$ if $\Lambda_\sigma>0$, or
   $f_j(k)<0\le g_j(k)$ if $\Lambda_\sigma<0$.

The same assertion holds in the other row after the proper
reversal $(x,y,z)\mapsto(1-z,H-y,1-x)$. Thus in particular,
if the two slopes have the same sign, **both** thresholds
must be shared with other inner corners of the specified kind.

## A variation using only negative tilts

The argument uses the [negative tilt area test](NEGATIVE_TILTS.md).
Fix either sign $\sigma$ and a sequence of gaps
$$
      \Phi_1(\sigma s)\le\gamma_1 s^2/4\qquad
           (r\le s\le B_0T),\qquad r/T\to0,\qquad T\to0 .
$$
For $0<a_0<b_0<B_0$ and fixed $c_0>0$ consider the outer
graph in that test at differentiability points with
$$
            a_0T\le\sigma t\le b_0T,\qquad d_1\le-c_0t^2 .        \tag{1}
$$
On both signs the [signed cuts](SIGNED_CUTS.md) give
$\Psi_2(\sigma s)\le Crs$ up to any fixed $bT$ with $b<B_0$.
This preliminary estimate needs no direction at either threshold.
Choose $b_0<b_1<b<B_0$ and $0<a_1<a_0$. Use the **original**
trace and its labels. Choose a continuous cutoff $\chi$ equal
to one on (1), supported where $a_1T\le\sigma v\le b_1T$ and
$d_1\le-c_0t^2/2$ on the local patch. Here $v=t+O(t^2)$.
Every changed first row is already full on $B$. Indeed a
transverse failure in the partial row would have $Y_1\le1+O(T)$,
where $P_1(Y_1)\ge\Delta_1\ge cT^2$ by the sign of $d_1$ and
the gap, contrary to $\Psi_1(t)=o(T^2)$.

At fixed $r,T$ let $\delta\downarrow0$. Interpolate the first
row and its position toward the centered end with weight
$\delta\chi/t^2$ at fixed $v,a$, as in
[the centering inequality](SMALL_MARGIN.md#centering-one-row).
Every transverse inequality of this row on $B$ now has margin
at least $c\delta\chi$. The speed in $c$ per unit $\delta\chi$ is
$$
                  w=-d_1/((1-\kappa_1a)t^2)
$$
bounded above and bounded away from zero on the support.

Next apply the [simultaneous correction](END_CORRECTION.md#a-simultaneous-correction-at-the-upper-end)
in independent coordinates $(c,t,a)$, with displacement
$$
       \delta\chi\zeta(C,R,-L),\qquad R=-C/\kappa_1 .
$$
Here $C\kappa_2<-(\sup |w|+1)|\kappa_2|$, $L$ is sufficiently
large, and $\zeta$ rises continuously from zero to one on
$KTr\le d_2\le2KTr$ with constant values outside, for $K$
sufficiently large. Keep the interpolated first position in
the expression based at $Y_{01}$ and recompute the second
outer and height supports on $B$. Both labels can be kept
where present. No lower height test can cost material.

For precision, the correction preserves $d_1$ and costs only
$o(1)\delta\chi$ in the first planes near equality, since
$q_1\to0$ and the derivative of normalization tends to zero.
The first margin persists. No previously satisfied second
transverse branch can fail. On the correction support an
equality with its outer witness has $P_2(Y_b)\le C'Tr$
by the inner support bound, hence $Y_{02}-Y_b\ge c>0$
for $K$ large using $\Delta_2\ge c_*|d_2|$. This applies
also in the limit $\delta\to0$ at fixed $r,T$ of any
hypothetical failures. The derivative per unit of the
correction at such pairs is
$(\kappa_2R-L)(Y_{02}-Y_b)+o(1)<0$ as $T\to0$. The first
change keeps this row fixed. Use a final extremizer to
compare, exactly as in the simultaneous correction.

## The places where connectedness matters

For the fixed gap and cutoff let $K_T$ be the set of limiting
points in $B$ of material lost as $\delta\downarrow0$. It
is compact, possibly empty. We need a common strictly improving
direction only **at each point of $K_T$**, using the old active
branches, with the direction allowed to depend on the point
and on $T$. If these directions exist, then the area of (1)
is at most $CTr^2$, with a constant independent of these
directions.

Here are the details. At fixed $T,r$ the changed tests with
the original indices converge uniformly to the original
tests. All losses are arbitrarily close to $K_T$ for sufficiently
small $\delta$ by compactness. The
[displacement retaining the survivors](MOVING_SLABS.md#local-changes-preserve-the-material-component)
therefore applies with boxes covering $K_T$ and a cutoff one
on a neighborhood of $K_T$. There is no need for a uniform
box radius or displacement size as $T\to0$. The displacement
is used only to join survivors and the volume estimate counts
the actual lost set. The boxes can be disjoint from the first
outer graph and within the strict diameter margin.

Indeed every loss has the old second height branch true and
its transverse branch false. In particular $Y_2=1+O(T)$.
At $d_2\le-2KTr$ that transverse failure is impossible since
$P_2(Y_2)\ge (Y_{02}-1)|d_2|/2>\Psi_2(v)$ for large $K$.
For $\zeta=1$ the limiting rate for the second height
difference at top witness $m$ is
$$
                    (w+C)(u-x_m)-L(1-z_m)<0 .
$$
At $z_m=1$ this follows from $x_m=\alpha_2$, and the rest
follows by compactness and increasing $L$. This excludes
loss there as well. Consequently all losses have
$|d_2|\le2KTr$. In the second chart they have
$$
                0\le X_2\le CTr,\qquad |q_2|\le Cr .             \tag{2}
$$
Compare the old transverse failure with the support bound at
$(1+\eta)v$ using $(1+\eta)b_1<b$. This gives (2) as in
[the volume estimate](GAP_AREA.md#the-volume-cost). For
$q_2$ and $X_2+C_5TrY_2$ fixed, decreasing $Y_2$ improves
both alternatives of all possible losing gates, since their
new tilts are bounded by $CTr$ at sufficiently small $\delta$.
An old material point passes all these new gates after a shift
of $O(\delta)$ on this line. Every lost point therefore lies
within $O(\delta)$ of the common endpoint of the rays. The
projected area is $O(Tr^2)$ and the volume loss is $O(\delta Tr^2)$.

At each target graph point every active plane has $\chi=1$
by uniqueness of its slopes. By compactness and the first
margin its outward gain divided by $\delta$ has lower limit at
least a fixed $c>0$. The free box has no other limiting test.
The added segments join the unchanged material there.
Fatou's lemma and maximality give the claimed area estimate
as in [the graph gain](GAP_AREA.md#counting-the-gain).
All its constants are independent of the choice of displacement
boxes at this fixed $T,r$.

## Extracting the obstruction

If the directions on $K_T$ existed eventually on every
such sequence for both signs and every fixed choice of
the band constants, the area estimate would contradict
[the negative tilt lemma](NEGATIVE_TILTS.md). Thus on some
sequence there are $b_j\in K_{T_j}$ with no strictly
improving direction. They tend to $k$ by (2) and the height
estimate, proving $k\in B$. A direction strictly improving
all branches at $k$ would do so in a neighborhood, by
compactness, which proves the second assertion.

For each $j$, pass to limits of the losing poses and final
top witnesses as $\delta\downarrow0$ at fixed $T_j,r_j$.
Write $v_j$ for the resulting original slope. The original
height difference at $b_j$ is exactly one, and the resulting
witness $m_j$ attains the original height maximum. Pass
to another subsequence so $m_j\to m$, $w_j\to w_*>0$
and $\zeta_j\to\zeta_*$. Using the final extremizer in the
old comparison and dividing the adverse height change by
$\delta\chi$ gives
$$
       0\le w_*(u-x_m)+\zeta_*\big(C(u-x_m)-L(1-z_m)\big).
$$
If $x_m>u$ the right side is strictly negative at both zero
and one for $\zeta_*$, hence throughout. This proves $x_m\le u$.

By [selection of the height extrema](END_CORRECTION.md#selecting-the-ends)
the top point $m$ maximizes $\sigma G$ on the top and
$$
                   1=Y_2(b_j)+|v_j|\Lambda_\sigma+o(T_j).
$$
Indeed the old middle row is $e_y+v_j\nabla G+O(T_j^2)$
and one can sandwich its maximum using a fixed maximizing
point on the top and the actual extremizer. In case
$\Lambda_\sigma=0$ the relation
$\kappa_1(x_m-u)+\kappa_2(z_m-1)=0$ with both differences
nonpositive forces both differences strictly negative, since
$(x_m,z_m)=(u,1)$ is impossible by the line equation at the
top and $\kappa_2\ne0$. The two coefficients have opposite signs.

Otherwise (2), $r_j=o(T_j)$ and $|v_j|\asymp T_j$ imply
$$
        \frac{b_j-k}{|v_j|\,|\Lambda_\sigma|}
              \longrightarrow -\operatorname{sign}(\Lambda_\sigma)D
$$
in the second chart. Apply the
[line direction test from either end](LINE_DIRECTIONS.md#approaching-from-either-end-of-the-line).
Its obstruction gives precisely the second alternative, including
the signs at $k$ for the approaching gates. This proof does
not exclude that alternative or the aligned top in the first one.

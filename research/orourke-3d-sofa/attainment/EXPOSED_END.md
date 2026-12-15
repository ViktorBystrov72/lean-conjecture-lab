# A simultaneous cut near the boundary of the projected end

Use the notation of [the end cut](NEGATIVE_TAIL.md#the-price-of-lifting-a-tail).
The end $E$ of row $j$ is in $Y=0$. Write $P=(X,U)$, where the
unit transverse square is $[0,1]^2$ in either signed convention.
Let $C$ be the convex hull of $P(E)$. All supports below belong
to the original maximizer $B$. Use an inclusion-minimal connected
compact subset $B'$ of volume $V$ for the actual cuts.

**Lemma.** Let $r\downarrow0$ and take any family of height
forms $J_q$ of rotations tending uniformly to the base switch.
Given $D>0$ impose, for every such form,
$$
             J_q(m)\ge\min_B J_q+Dr,\qquad m\in B'.              \tag{1}
$$
If the horizontal coefficient of each form has length at least
$Mr$, the volume cost divided by $r$ has upper limit at most
$$
       2D\,\big|\{z\in C:\operatorname{dist}(z,\partial C)
                                      \le D/M\}\big| .          \tag{2}
$$
The area on the right tends to zero as $M\to\infty$. If $E$ is
null, the cost is $o(r)$ with no restriction on the coefficient.

Indeed write $J_q=\lambda Y+v\cdot P$ up to a constant, with
$\lambda\to1$. Every removed point approaches $E$. Compare its
value to a point of $E$ minimizing $v\cdot P$. Since $Y\ge0$,
$$
              (v/|v|)\cdot P(m) < \min_C (v/|v|)\cdot z + D/M .
$$
Every limit of the projections lies in the closed strip of (2),
by taking a limit also of the unit directions. A ball of radius
greater than $D/M$ in $C$ about such a limit would violate the
inequality in the opposite direction. The removed projections
eventually lie in every neighborhood of the strip. Each axial
line loses length at most $2Dr$ since every derivative $\lambda$
is at least $1/2$ and all original lower bounds hold. This proves
(2) by outer regularity. The boundary of a compact convex planar
set is null, including when it has empty interior. For the null
end use $P(E)$ itself instead of the strip.

Several families with different constants may be used together,
paying at most the sum. We can also impose cuts at **all** the
sources, regardless of the horizontal coefficients, with depth
$D' r\chi(U)$, where $0\le\chi\le1$ is a fixed Lipschitz function
supported on intervals of total length $l$. This costs at most
$2D'rl$ and gives a full margin $D'r$ wherever $\chi=1$. We
use this for a narrow neighborhood of an extreme $U$ coordinate
of $E$, and may include the base form $Y$.

The joint survivors are compact and connected and keep the free
disk. Use the [inward field at the end](END_VARIATION.md#an-end-cut-with-variable-depth)
for $B'$ with the original active data. The family is finite in
the choices of $D,D',\chi$, so the positive axial derivative of
the field dominates the uniform tilt error and $O(r)$ Lipschitz
cost of the right sides for all sufficiently small $r$. All lost
points approach the end, so the same proof by flowing the surviving
points to a connected image applies. A family indexed by a
nonclosed set can be closed with its prescribed depth.

## Which rotations qualify

Write $u=\sigma s_i$, $v=-k_i$, $x=k_j$ in the row chart at
the switch. In row $j$ the two horizontal coefficients of its
height form have first-order part $(-x,-\sigma\nu_j v)$.
They vanish identically when $x=v=0$, for **all** small $u$,
because both transverse rows are then horizontal. The derivative
with respect to $(x,v)$ is continuous and is an isometry at the
origin. Integration along the segment from $(u,0,0)$ therefore
gives length at least $\sqrt{x^2+v^2}/2$ throughout a small chart.
This estimate concerns the actual height form and does not lose an
additive $O(u^2)$.

Suppose the changes of the rotation coordinates at all the sources
are bounded by $A r$. Choose $D$ greater than the uniform Lipschitz
cost in the height differences. Then every point which used the
height alternative at the old source against $B$ still passes
against the survivors at the new pose. One can leave a further
margin $D_0 r$ simply by adding $D_0$ to $D$ before choosing
$M$. This also applies on intermediate segments subject to the
same size bound. None of these estimates uses the cardinality
of the family of sources.

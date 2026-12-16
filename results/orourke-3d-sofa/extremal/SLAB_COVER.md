# Length independence for passages covered by the two slabs

Let $B$ be a compact connected material body. Let $H$ be a compact connected family of admissible poses in $K_M$ containing actual entry and exit placements. An ordinary passage gives such a family by its image. At each pose $g$, define the two exterior depths
$$
d_x(g)=\max(0,-\min_{gB}x),\qquad
d_z(g)=\max(0,\max_{gB}z-1),\qquad
\delta(H)=\max_{g\in H}\min(d_x(g),d_z(g)).
$$
The maxima exist by compactness. Full containment in at least one transverse unit slab at every pose is equivalent to $\delta(H)=0$. The slabs are $0\le x\le1$ and $0\le z\le1$ since the common outer walls already give $x\le1$ and $z\ge0$.

Write $V_{\mathrm{cov}}(M)$ for the supremum among continuous passages having this cover, and $W_{\mathrm{cov}}(M)$ for the analogous relaxed supremum. For all $M'\ge M>0$, we prove
$$
|B|\le (1+\delta(H))^3 V_{\mathrm{cov}}(M').
\tag{1}
$$
In particular the cover suprema coincide at every length at least four, and both equal the stabilized distant-turn value $V^*(K_6)$. The ordinary and relaxed values for the unrestricted $K_4$ problem can each exceed this common value only through simultaneous protrusion. [Earlier finite-pose orientation criterion](ORIENTATIONS.md) · [Stabilization](../upper/SEPARATION.md)

## Shrinking with a continuous switch of translation

Fix $0<s<1/(1+\delta(H))$. Choose $\epsilon>0$ so small that $s(1+\delta(H))+2\epsilon<1$. Scale the material uniformly to $sB$. For an old world point $(x,y,z)$ in a pose, put
$$
x'=sx+1-s-\epsilon,\qquad z'=sz+\epsilon,\qquad
y_L=sy+\epsilon,\qquad y_U=s(y-M-1)+M'+1+\epsilon.
$$
The two possible height coordinates each lie in $[\epsilon,M'+2-\epsilon]$, using $0\le y\le M+2$, $M'\ge M$, and $s+2\epsilon<1$. The outer walls for $x',z'$ also have margin $\epsilon$.

In each pose set
$$
A=(\min x'-\epsilon)_+,\qquad C=(1-\epsilon-\max z')_+,\qquad
\lambda=\frac{A}{A+C},\qquad y'=(1-\lambda)y_L+\lambda y_U.
$$
At least one of $\min x\ge-\delta(H)$ and $\max z\le1+\delta(H)$ holds. In the first case $\min x'>\epsilon$, and in the second $\max z'<1-\epsilon$. Thus the denominator in $\lambda$ is strictly positive. These translations depend continuously on the pose because the extrema over the fixed compact $B$ do.

If some transformed point has $x'<\epsilon$, then $\lambda=0$ for the whole pose. Its old $x$ was negative and consequently $y\le1$. This yields $y'=y_L\le1-\epsilon$. If some transformed point has $z'>1-\epsilon$, then $\lambda=1$ for the whole pose. Its old $z$ was greater than one and hence $y\ge M+1$. This yields $y'=y_U\ge M'+1+\epsilon$. These are the two reentrant clauses of $K_{M'}$, each with margin at least $\epsilon$ in an appropriate branch. The positivity of $A+C$ also ensures the full body lies strictly inside at least one transverse slab at every transformed pose. [Scalar transformation checked in Lean](SlabCover.lean)

The map is a rigid pose of the scaled body at every instant: the rotation is unchanged, and the displayed $(x',y',z')$ is $s(x,y,z)$ plus a translation that depends only on the old pose. Before applying the map, extend the entry placement far enough to the left and the exit placement far enough up. Along these axial extensions the smaller exterior depth is zero, so $\delta(H)$ is preserved. Their transformed ends have $\lambda=0$ and $\lambda=1$, respectively, and have strict clearance of the endpoint inequalities as well.

The image of the extended family is compact and connected. A sufficiently fine finite union of closed rational cubes meeting $sB$ is connected, contains $sB$, and stays within a uniform small distance of $sB$. By the strict wall and slab margins, there is an open neighborhood of the transformed pose family in which this polycube still fits and satisfies the cover. The component of this neighborhood containing the connected family is path connected in $SE(3)$. Its path joining the marked ends gives an ordinary covered passage of volume at least $s^3|B|$. This is the uniform-clearance argument in the [relaxation proof](RELAXATION.md#gaining-clearance-by-shortening-the-corridor), here with nondecreasing length. Taking $s\uparrow1/(1+\delta(H))$ proves (1).

## Consequences at clear length four

For $M'\ge M\ge4$, (1) gives $W_{\mathrm{cov}}(M)\le V_{\mathrm{cov}}(M')$. The [compression lemma](ORIENTATIONS.md#which-supremum-can-be-larger) gives $V_{\mathrm{cov}}(M')\le V_{\mathrm{cov}}(M)$: the diameter bound is strictly less than six and the compression changes only the world $y$ translation, so it preserves the slab cover. Together with $V_{\mathrm{cov}}(M)\le W_{\mathrm{cov}}(M)$ these are equalities. At $M=6$, simultaneous protrusion is impossible by the diameter bound, so this common value is $V^*(K_6)$.

In particular, if a body has volume $v>V^*(K_6)$ and traverses $K_4$, each witnessing ordinary or relaxed pose family has a pose at which **both** exterior depths are at least
$$
\bigl(v/V^*(K_6)\bigr)^{1/3}-1>0 .
$$
This follows by applying (1) to each family separately. The estimate also applies to any relaxed maximizer at $K_4$ when its volume exceeds the distant-turn value. It reduces comparison with the distant-turn problem to passages with genuinely simultaneous protrusions.

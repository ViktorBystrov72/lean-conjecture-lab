# Compact limits of passages and a one-sided length limit

Let $V(M)=V^*(K_M)$ for compact connected bodies as in [the problem statement](../SOURCES.md). A **continuum of poses** is a compact connected subset of $SE(3)$. Call a placement family a relaxed passage of $B$ if every pose places $B$ in $K_M$ and the family contains an entrance and an exit placement of the whole body. Let $W(M)$ be the supremum of volumes under this relaxation. Every continuous passage supplies its compact connected image.

For $M>2+\sqrt2$ the following facts hold.

* $W(M)$ is attained by a compact connected body and a continuum of poses.
* $W(M)=\lim_{m\uparrow M}V(m)$. Consequently $W(M)=V(M)$ at every left-continuity point of $V$. There are at most countably many exceptions.
* At a continuity point with real algebraic $M$, the numerical value $V(M)$ can in principle be enclosed to any requested rational accuracy by a terminating finite procedure. This covers the stabilized constant at $M\ge6$ using the representative $M=7$.

The proof explains why simply taking Hausdorff limits of motions does not settle the exact benchmark. In particular the equality $W(4)=V(4)$ and the existence of an ordinary passing maximizer for $K_4$ remain open here. Even equality of the two suprema does not imply existence of a maximizing path.

Two quantitative refinements describe what would suffice at four. Shortening the corridor gives an explicit uniform length budget after scaling. A bound on loss between connected components of the inner material would recover the relaxed volume at the original length. Concrete corridor examples show why neither short rotation arcs nor a uniform boundary-area estimate establish the respective bounds by themselves. [Pose length](LENGTH_BUDGET.md) · [Inner components](EROSION_TRANSFER.md)

## Gaining clearance by shortening the corridor

For $0<m<M$, set $s=(m+1)/(M+1)$ and $a=(1-s)/2$. The affine embedding
$$
F(x,y,z)=(sx+a,sy+a,sz+a)
$$
puts all of $K_M$ inside $K_m$ with a uniform margin $a$ in the following sense. All four outer walls of $K_m$ have slack at least $a$, and at each reentrant wedge at least one of its defining alternatives has slack at least $a$. In the lower arm the transformed $y,z$ belong to $[a,1-a]$. In the middle arm $x,z$ belong to this interval. In the exit, $x\in[a,1-a]$ and $m+1+a\le y\le m+2-a$, by $s(M+1)=m+1$. The largest transformed $y$ anywhere is $m+2-a$, the smallest $a$. These checks also cover the two corner cubes. Thus a coordinate perturbation smaller than $a$ preserves membership.

If $g=(R,b)$ is in a relaxed passage for $B$, then $sB$ in the pose $(R,sb+(a,a,a))$ lies strictly inside $K_m$. The transformed poses form a compact connected set. At the ends translate as far along the entrance and exit arms as desired, to ensure strict clearance from their axial cutoffs as well. In the entrance this is a translation to negative $x$ and in the exit it is a translation to positive $z$. For the short initial portion required to leave the corner in the entrance case, both $y,z$ already lie strictly between zero and one, so this translation retains clearance. The enlarged pose family is still compact and connected.

For every sufficiently small $h>0$, the union $Q_h$ of the closed grid cubes of side $h$ meeting $sB$ is connected, contains $sB$, and lies within $\sqrt3 h$ of it. Connectedness follows because the union contains the connected set $sB$ and every included cube meets it. All transformed poses, and a neighborhood of them, are admissible for $Q_h$ by the uniform margin and compactness. An open neighborhood of a connected set in the Lie group $SE(3)$ has one path component containing the set, since components of open sets there are open and path connected. Joining the two chosen endpoint poses inside that neighborhood gives an ordinary continuous passage for $Q_h$. This establishes $V(m)\ge s^3 W(M)$. The polycube and its path may be chosen semialgebraic: the polycube already has that property on a rational grid, and connected components of its semialgebraic pose space are semialgebraically path connected.

There is also an elementary monotonicity inequality for all positive lengths. Put $u=(m+2)/(M+2)$ and map $(x,y,z)$ to $(ux,uy,uz)$. The lower transverse intervals map into $[0,1]$, and the exit heights map into $[m+2-u,m+2]\subset[m+1,m+2]$. The middle part maps either into the new middle arm or into the new upper corner cube. Hence a passage scales to a passage of volume multiplied by $u^3$, and
$$
\frac{V(m)}{(m+2)^3}\ge \frac{V(M)}{(M+2)^3}.
$$
For a strong endpoint translate the final copy farther upward if needed. The normalized function is monotone, giving both one-sided limits on the range of finite suprema and at most countably many discontinuities.

## Compactness and attainment for the relaxed problem

For lengths $m>2+\sqrt2$ the [diameter lemma](../upper/SEPARATION.md) gives a common bound $D_0<6$ on ordinary traversing bodies. The proof there gives a uniform constant: one may take the maximum of $\sqrt2/\sin(\pi/8)$ and the square roots of the two strict rational upper estimates for the squared diameter. It follows that a relaxed passing body at $M>2+\sqrt2$ has diameter at most $D_0$. Indeed its contracted copies with factors $s=(m+1)/(M+1)$ in the preceding construction are contained in ordinary traversing polycubes, and $s\to1$ as $m\uparrow M$.

Translate the material coordinates so $0\in B$. All such bodies now lie in a fixed compact ball. Use the normalized poses of [the orientation theorem](ORIENTATIONS.md), so $b_x=1-x_+$, $b_z=-z_-$; because the origin is present, $b_y\in[0,M+2]$. All rotations and translations are in one compact metric space, even along a sequence of lengths in a bounded interval above $2+\sqrt2$. Normalization preserves a continuous image or a continuum of poses and supplies both normalized endpoints.

Take a sequence of such bodies $B_n$ and corresponding compact connected pose sets $H_n$, at $M_n\to M$. Compactness of the nonempty compact subsets of a compact metric space gives Hausdorff-convergent subsequences of both, and of one pair of marked endpoint poses per family. The limits $B,H$ are compact and connected with the marked poses in $H$. For $p\in B$ and $g\in H$, choose $p_n\in B_n$ and $g_n\in H_n$ tending to them. Membership $g_np_n\in K_{M_n}$ passes to $gp\in K_M$, using the finite closed wall clauses. Widths, normalization and the normalized endpoint inequalities also pass to the limit. Straight axial approaches again give a relaxed passage with actual end placements. Volume is upper semicontinuous for bounded compact sets in Hausdorff distance, by continuity from above of Lebesgue measure on decreasing bounded neighborhoods. Thus $|B|\ge\limsup|B_n|$ on a subsequence realizing the limsup.

Using a maximizing sequence at a fixed $M$ proves attainment of $W(M)$. Applying the same argument to ordinary passages with $m_n\uparrow M$ and volumes approaching their respective suprema gives $\limsup_{m\uparrow M}V(m)\le W(M)$. Contracting a relaxed maximizing body gives the reverse limit inequality. A Hausdorff limit of images of paths may in general be connected without being path connected. The proof establishes attainment in the category actually preserved by this limit.

For an individual compact body there is a finite obstruction formulation. A relaxed passage exists precisely when every finite subset of the body has an ordinary passage. The forward implication uses semialgebraic path connectedness of components for a finite point set, applied to the same pose continuum. For the reverse implication take nested finite nets with dense union in $B$, including a fixed marked point. Use their full compact normalized pose traces and the marked endpoints in the limiting argument above. The finite subsets need no connectedness for this argument; their diameter is bounded by the diameter of the fixed $B$.

## Finite enclosures

Here is an exact, inefficient procedure for bracketing the two relevant one-sided limits. Fix a real algebraic $M>2+\sqrt2$. Use nested cubic grids $h=2^{-j}$ in the material cube $[-8,8]^3$, and enumerate finite unions of their cells that are connected and contain the origin. The width of this material cube allows any body anchored at zero from the compactness proof and its sufficiently fine cubical covers. Edge and vertex contacts count for connectedness. Closed rational polycubes have volume given by counting their distinct cells.

For the lower list, decide ordinary traversal of each union in $K_M$ and take the largest volume $L_h$ (zero for an empty list). For the upper list, relax every scalar wall inequality by $2h$ in the outward direction, including each disjunct in a wedge and the end-arm inequalities. Decide traversal in the resulting enlarged problem, and take the largest volume $U_h$. These are finite semialgebraic computations. Feasibility of all points of the moving polycube in the corridor is first-order over the reals for a fixed pose. After quantifier elimination the pose set and its endpoint subsets are semialgebraic, and connectivity between endpoint subsets can be decided by a cylindrical algebraic decomposition with a component or roadmap algorithm.

For all sufficiently small $h$ one has $L_h\le V(M)\le W(M)\le U_h$. For the last inequality cover an anchored relaxed maximizing body by the cubes meeting it. Every point of a selected cube is within Euclidean distance $\sqrt3 h<2h$ of the body. Its pose continuum therefore has strict clearance in the enlarged wall system, and can be replaced by a path as above. Moving the marked endpoint poses far enough down the two end arms before this covering ensures their endpoint requirements too. Conversely, any sequence of winning upper-list polycubes has a subsequence of Hausdorff limits of bodies and normalized pose traces. For the enlarged walls the admissible normalization is $b_x=1+2h-x_+$ and $b_z=-2h-z_-$. Their compact limits give a relaxed passage at $M$, so $U_h\to W(M)$.

The lower lists contain the cubical covers produced by contracting a relaxed optimizer from any $M'>M$ into $K_M$. In particular
$$
\liminf_{h\downarrow0}L_h\ge \lim_{M'\downarrow M} V(M').
$$
At a continuity point the lower and upper lists therefore converge to the same value. Enumerating until the rational gap falls below a requested tolerance terminates at such a point, without a prescribed rate. At the concrete input $M=4$ this supplies valid upper and lower enclosures; an arbitrarily accurate stopping guarantee there would require an additional argument about continuity or some other way of closing the gap. No value or closed form for the supremum is inferred from this procedure.

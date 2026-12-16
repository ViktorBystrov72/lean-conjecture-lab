# Uniform volume control for arbitrary families of poses

An exact way to optimize the sofa for a fixed continuous passage is to intersect the inverse corridor at all its poses and take a largest connected component. This note bounds the volume error of that intersection, uniformly over the number and arrangement of poses. It gives a geometric restriction on the boundary of any component that is maximal under inclusion for its passage.

Fix a closed rectangular material block $D$ in a ball of radius $R$ about the origin. For a nonempty compact set $G\subset SE(3)$ put
$$
E_G=D\ \cap\!\bigcap_{g\in G} g^{-1}K_M.
$$
End placements may be imposed by intersecting with fixed additional closed boxes or square half-tubes. For $K_4$, the diameter bound $<6$ and an entrance placement allow an initial body frame with its whole body in $[-6,0]\times[0,1]^2$. A block with this side length can be centered in a ball of radius $\sqrt{38}/2$. For a fixed passage impose the entrance and exit constraints as well when selecting a component.

**Theorem.** The boundary of $E_G$ is contained in the union of at most 98 graphs, each with Lipschitz constant $1+\sqrt2$ over a plane. The same union covers the boundaries of *all* its connected components. For $\delta>0$,
$$
\operatorname{vol}\{p:\operatorname{dist}(p,\partial E_G)\le\delta\}
\le 588\pi(R+\delta)^2\delta.
$$
The empty boundary is allowed. Both constants are independent of the time parametrization and the trace $G$. A rectifiable boundary and a uniform linear volume-error bound follow even when the trace contains infinitely many orientations.

### Exterior cones

For a point $p\in\partial E_G$, either $p$ lies on a block face or $gp\in\partial K_M$ for some $g\in G$. Indeed if $p$ is in the block interior and $gp$ is interior for every $g$, compactness makes the minimum distance to the closed world boundary positive. The point would be interior to $E_G$. The same argument includes fixed endpoint restrictions.

The corridor complement consists of four open half-spaces and two open wedges, both with orthogonal inward normals. At any corridor boundary point one of the six forbidden sets has that point in its closure. From that point an entire open circular cone of half-angle $\pi/4$ extends into the forbidden set. For a wedge with inward unit normals $a,b$, take axis $(a+b)/\sqrt2$: any direction making angle less than $\pi/4$ with the axis has strictly positive dot product with both normals. The cone has **infinite** radius. The statement is invariant under the inverse rigid pose. Faces of the material and endpoint restrictions give exterior half-spaces.

### Finitely many graph directions

Use normalized integer vectors with largest absolute coordinate equal to 2. There are $5^3-3^3=98$ such vectors before normalization. Given any unit cone axis $v$, rescale it to largest absolute coordinate 2 and round to the nearest integer vector $k$. At least one coordinate is unchanged, so the error is at most $\sqrt2/2$. The rescaled axis has norm at least 2 and positive dot product with $k$. Its angle from $k$ thus has sine at most $\sqrt2/4<\sin(\pi/8)$. A cone of half-angle $\pi/8$ about the rounded direction is contained in the original exterior cone.

For each direction $e$ in this list, take all boundary points admitting that open exterior cone. For two different points $p,q$ in the same class, neither $q-p$ nor $p-q$ can lie in the indicated cone, since both points are in $E_G$. Consequently
$$
|(q-p)\cdot e|\le\cot(\pi/8)\,|\operatorname{proj}_{e^\perp}(q-p)|.
$$
Projection of the class is injective, and its height is a Lipschitz function with constant $L=\cot(\pi/8)=1+\sqrt2$. Each nonempty class function extends with the same constant to the whole plane, for instance by the infimum of its value at $u$ plus $L|u-v|$ over points $u$ in its domain. For a connected component $C$ of the closed set $E_G$, one has $\partial C\subseteq\partial E_G$: an interior ball of $E_G$ containing a point of $C$ is connected and belongs to $C$.

The $\delta$-neighborhood of a class projects to a disk of radius $R+\delta$. At each projected point $v$ its height differs from the extended function by at most $\sqrt{1+L^2}\,\delta<3\delta$. This follows by projecting a displacement of length at most $\delta$ into horizontal and vertical components and applying Cauchy–Schwarz. The same bound holds for closures, if a distance infimum is only approached. Integration and summation over 98 directions give the asserted volume. In particular each boundary has zero three-dimensional measure. Its two-dimensional Hausdorff measure is finite since it lies on finitely many Lipschitz graphs over bounded disks.

### Quantitative comparison of traces

Equip poses with the metric $d_D(g,h)=\sup_{p\in D}|gp-hp|$ on a full-dimensional block. Let $G,H$ have Hausdorff distance at most $\delta$ in this metric. For $p\in E_H\setminus E_G$ some $g\in G$ has $gp\notin K_M$. Choose $h\in H$ within $\delta$ of $g$. The point $h^{-1}gp$ lies outside $E_H$ at distance at most $\delta$ from $p$. Thus $p$ lies in the $\delta$-neighborhood of $\partial E_H$. Here both intersections use the same fixed block and endpoint restrictions. Exchanging $G,H$ bounds the opposite difference, and gives
$$
\big|\operatorname{vol} E_H-\operatorname{vol} E_G\big|
   \le 588\pi(R+\delta)^2\delta .
$$
For a finite $\delta$-net $H\subset G$, the error is one-sided: $E_G\subseteq E_H$ and the same expression bounds the excess volume. To certify individual material points or a connected solid one still needs confinement throughout the intervals or a clearance test. The bound controls total volume; small changes in the trace could cut a thin connection. The [record certificate](../README.md) verifies connectivity separately.

For a fixed trace and a largest component $C$, the union of grid cubes of side $h$ contained in $C$ loses volume at most $588\pi(R+\sqrt3h)^2\sqrt3h$. Each omitted point of $C$ is within one cube diameter of its boundary. The union of the retained cubes may have several components. This gives a uniform total-volume approximation for continuous motions without imposing any mathematical smoothness on a putative maximizing trace.

### How much could the saved trajectory still carry?

For the specific [512-knot motion](../motion.txt) in $K_4$, the volume of *any* material it can carry, even allowing disconnected material and weak traversal, is at most
$$
129659887585/68719476736=1.886799692656\ldots .
$$
Refining to 16,352 poses and $N=8192$ gives the stronger cap $1036507541899/549755813888$. Run the same script with `--subdivisions 32 --grid 8192`. Both outer results here concern the original twice-smoothed absolute motion in `motion.txt`.

Together with the connected inner certificate of $129297652365/68719476736$, this leaves under $0.005272$ volume to gain on the existing trajectory. A construction of volume $1.89$ would require changing the motion. This upper bound is specific to the indicated absolute poses.

The endpoint placements alone give $0\le y,z\le1$ in material coordinates and $-8\le x\le3$: the start sends $x$ to $x-3$ in the entrance, while the final world height is $8+x$ in the exit. Cover these possible material positions by three four-unit blocks ending at $x=-4,0,4$. Test the 4,088 poses at the left ends of the eight equal subdivisions per knot segment. Every point following the entire motion must pass these individual tests. At each pose use all six clauses of the full $K_4$.

The checker uses nonnegative block coordinates $(u,v,w)$ for the material point $(x_{\rm right}-u,v,w)$. It rounds each coefficient of the signed wall **upwards**, after multiplication by $2^{24}$. A passing point of a cell forces the maximum of the rounded wall to be nonnegative for one alternative of each clause. On a cell of side $1/N$ the difference of maximum and minimum of the rounded row is its gradient's $\ell^1$ norm divided by $N$. Adding this quantity rounded up to its constant term implements the required outer test with the existing minimum-based column counter. Different walls may be witnessed by different points, so the resulting count overestimates feasible material. The two extra longitudinal blocks have zero possible cells. This calculation does not impose the original search block as an assumption.

From the repository root run
```sh
python3 results/orourke-3d-sofa/variational/path_cap.py --subdivisions 8 --grid 4096
```
The quicker default of one pose per knot segment and $N=1024$ proves the coarser cap $2036998123/1073741824<1.90$. The interval between these outer certificates and the [continuous-motion inner certificate](../README.md) uses exact rational bounds in both directions.

## Checking a binary clause throughout a convex cell

Let $f,g$ be the two affine control rows of a binary clause, and $P$ a compact convex polytope. The entire polytope satisfies $f\ge0$ or $g\ge0$ pointwise precisely when there is a number $t\in[0,1]$ for which $tf+(1-t)g\ge0$ at every vertex. Indeed the image of $P$ under $(f,g)$ is compact and convex. If it avoids the open negative quadrant, a weak separating linear functional has both coefficients nonnegative, because the quadrant is unbounded in both negative coordinate directions. Its supremum over that quadrant is zero. Normalize the coefficients to sum to one. The converse follows directly from the nonnegative coefficient signs. [Scalar implication in Lean](../Motion.lean)

This gives a finite exact test. A vertex with both values negative already fails the clause. A vertex with $f\ge0>g$ gives the lower bound $t\ge-g/(f-g)$, and one with $g\ge0>f$ gives the upper bound $t\le g/(g-f)$. All lower bounds must be at most all upper bounds. Equivalently, for two vertices with those opposite signs, writing the values as $(f_0,g_0)$ and $(f_1,g_1)$, compare $f_0g_1\ge g_0f_1$. This orientation of the determinant is [checked for the whole connecting segment](../Motion.lean).

For cuboids of fixed dimensions, the corner values can be written as $F+\delta_i,G+\eta_i$ with affine functions $F,G$ of the lattice anchor and fixed offsets $\delta_i,\eta_i$. In the determinant of two corner values the product $FG$ cancels:
$$
(F+\delta_i)(G+\eta_j)-(G+\eta_i)(F+\delta_j)
=F(\eta_j-\eta_i)+G(\delta_i-\delta_j)+\delta_i\eta_j-\eta_i\delta_j.
$$
Thus each particular failure at a vertex or at an opposite-sign pair of vertices is a conjunction of affine sign tests on the anchor. Along a fixed transverse column each such failure occupies an integer interval. A simpler sufficient test adds finitely many prescribed convex combinations of $f,g$ to the row choices. For example one can test their sum alongside the two original rows without changing the pointwise implication. Both tests keep the existing continuous-time argument: for each material point the full set of binary control clauses still forces an entire wall's control family to hold on the time subinterval.

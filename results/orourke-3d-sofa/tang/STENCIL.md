# A collar around every accepted voxel

The four-by-four-by-four voxel test in Tang's Remark 2.5 is geometrically sound for the snaky corridor. In fact, just the **32 nodes on the twelve edges** of that stencil certify a positive Euclidean collar around the entire central cube. The proof applies pointwise at every instant of a rigid motion. Its hypothesis is a certificate for the node trajectories over the whole time interval. [Tang, §§2.1–2.2](https://arxiv.org/html/2610.14051v1#S2) · [Scoring notebook, pinned revision](https://github.com/google-deepmind/alphaevolve_repository_of_problems/blob/8f447457957deac61e28bf1676746f0753b3b2f8/experiments/the_3d_moving_sofa/the_3d_moving_sofa.ipynb)

## The edge-stencil theorem

Write $Q=[0,1]^3$ in grid units. Let $E$ consist of the integer points of $[-1,2]^3$ with at least two coordinates in $\{-1,2\}$. Thus $E$ contains the eight corners and the two interior nodes of each of the twelve edges. Put

$$
c=\frac{1}{\sqrt2}-\frac{\sqrt3}{4}=0.2740940792\ldots
$$

Suppose the complement of a closed corridor $K$ is a union of open halfspaces and open right-angled wedges (intersections of two open halfspaces with orthogonal unit normals). For any rigid pose, any grid width $h>0$, and any grid cell, the following implication holds. If its posed edge nodes lie in $K$, the posed central cube **and its closed Euclidean $ch$-neighborhood** lie in $K$.

For $K_4$ the excluded halfspaces are $x>1$, $y<0$, $y>6$, $z<0$. The excluded wedges are $x<0,\ y>1$ and $z>1,\ y<5$. Checking the ranges $y\in[0,1]$, $y\in(1,5)$ and $y\in[5,6]$ recovers the three rectangular regions of the benchmark.

Testing only the eight outer corners can fail even at a fixed pose. The open wedge $x+y>1$, $x-y>0$ has perpendicular inward normals. None of the eight corners of $[-1,2]^3$ lies in it, whereas $(1,1/2,1/2)$ does. This local example fits near a reentrant edge of $K_4$ after a rigid alignment and uniform scaling.

### Proof

Pull any forbidden region back through the pose, translate the cube to the origin, and divide coordinates by $h$. Orthogonality of the normals is preserved. For a right-angled wedge let $a,b$ be its inward unit normals. For each $p\in Q$ we construct $k\in E$ with

$$
a\cdot(k-p)\ge c,\qquad b\cdot(k-p)\ge c .
$$

Put $r=1/(2\sqrt6)$, $D=[-1-r,2+r]^3$ and $n=a\times b$. In the plane of points
$q=p+t(a+b)+s n$, maximize $t$ subject to $q\in D$. This feasible polygon is compact since $a+b$ and $n$ are linearly independent. It contains $p$ in its relative interior. The point with $s=0$ and $t=(1+r)/\sqrt2$ is feasible because $\lVert a+b\rVert_2=\sqrt2$. Choose an extreme maximizer $q$. At least two coordinates of $q$ are on the boundary of their respective intervals. Otherwise one could perturb $q$ by a short line segment inside the plane, keeping the one active coordinate fixed if necessary, contradicting extremality.

Round each coordinate of $q$ to a nearest integer in $[-1,2]$, obtaining $k$. For the two active coordinates the rounding errors have magnitude $r$, and the remaining coordinate has error at most $1/2$ since $r<1/2$. Thus $k\in E$ and $\lVert k-q\rVert_2\le\sqrt{2r^2+1/4}$. Both normal projections of $q-p$ equal $t$. Cauchy–Schwarz now gives the two stated inequalities since
$(1+r)/\sqrt2-\sqrt{2r^2+1/4}=c$.

If $p+w$ with $\lVert w\rVert_2\le c$ were in the open wedge, its two strict inequalities would also hold at $k$. For a single halfspace take an outer corner maximizing its normal projection. The outer cube contains $p+[-1,1]^3$, so this corner gains at least one unit on any unit normal. This proves the theorem.

For a moving cube apply the result to each $t\in[0,1]$. A motion that is continuous in $SE(3)$ moves the fixed thickened body continuously. The theorem does not promote finitely many collision-free poses to a trajectory certificate. It also admits a numerical error budget. If each posed edge node lies within distance $\eta$ of $K$ at every time, the same proof gives a collar of radius $ch-\eta$ for $0\le\eta\le ch$. Indeed, if a point of that collar were outside, the constructed node would penetrate each halfspace defining that forbidden region by strictly more than $\eta$.

## Lean check of the full counting rule

[Stencil.lean](Stencil.lean) proves the full 64-node counting rule with a rational collar of $9h/50$. It formalizes a shorter argument. Round $p+(21/20)(a+b)$ coordinatewise. The rounded integer point belongs to $[-1,2]^3$, has rounding error of norm at most $\sqrt{3}/2<87/100$, and gains at least $21/20-87/100=9/50$ on both orthonormal directions. The two Lean theorems are `stencil_witness` and `collar_avoids_wedge`. The stronger edge-only bound above has a written proof. The following command runs the kernel check from the repository root.

```sh
lake env lean results/orourke-3d-sofa/tang/Stencil.lean
```

The axiom report for `collar_avoids_wedge` lists `propext`, `Classical.choice`, and `Quot.sound`.

## Implications for Tang's score

In the reference notebook `compute_sofa_volume` actually loops over four offsets in each of three grid directions. The retained arrangement is the union of cubes whose 64 nodes survive. Taking the closed $ch$-neighborhood of the union gives another feasible body whenever the node paths are exact. Thickening a connected union preserves connectedness. Positive distance from either bend at the benchmark endpoints leaves ample room for this collar, and axial translations carry the body arbitrarily far along the end arms.

For an exactly verified connected union of volume $V$, Brunn–Minkowski gives the lower bound

$$
\operatorname{vol}(U+\overline B(0,ch))\ \ge\
\left[V^{1/3}+(4\pi/3)^{1/3}ch\right]^3 .
$$

As an illustration, substituting $V=1.8558404$ and $h=0.001$ gives approximately $1.85784287$. **This substitution is conditional.** The published run records the total volume and gives connectivity evidence at coarser resolutions. It does not supply the largest connected component at the record resolution. It also uses ordinary floating-point calculations for node survival. Our theorem supplies the geometric counting step and a quantitative error budget. [Tang, Remark 2.5 and the paragraph “Connectedness”](https://arxiv.org/html/2610.14051v1#S2.SS2)

One detail relevant to an arithmetic audit is the condition `crit_angles > 1e-6` in `get_rotation_bounding_box`. In exact arithmetic this skips critical angles up to that cutoff. For a coordinate sinusoid $A\cos\theta+B\sin\theta+C$ with a critical point at $0\le\theta_*\le 10^{-6}$, the extremum differs from the endpoint value at zero by at most $\sqrt{A^2+B^2}(1-\cos\theta_*)$. Here the amplitude is bounded by the radius of the material block, $\sqrt{18}$. The resulting coordinate undercoverage is at most $\sqrt{18}\,10^{-12}/2$. The bound addresses this cutoff only. An audit of the published numeric path would also need the accumulated errors of the floating-point pose and arc computations. [Scoring notebook](https://github.com/google-deepmind/alphaevolve_repository_of_problems/blob/8f447457957deac61e28bf1676746f0753b3b2f8/experiments/the_3d_moving_sofa/the_3d_moving_sofa.ipynb) · [Tang's record artifacts](https://gist.github.com/Lomnus-ai/0208efd10e956eec39b5b2f8732613d5/79c9b3d3208b4d26e71f2dd54e778841da855b20)

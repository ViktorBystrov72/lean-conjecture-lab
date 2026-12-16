# Convex sections for positive planar-axis turns with roll

Consider two phased turns through $K_4$. Fix an oriented material longitudinal axis. During the lower phase it stays in the $xy$ plane and has nonnegative components along the entering and departing axes. During the upper phase use the analogous condition in its own bending plane. The body is in the unit perpendicular slab of its current phase. Axial roll, translations and backtracking within the yaw quadrant are allowed. The middle transfer is inside the square tube. These are restrictions on the motion.

For every such passage, taking the convex hull of each transverse material section preserves the whole continuous motion, compactness and connectedness. Thus a volume optimum for a prescribed pair of such paths may be sought among bodies with convex sections. For a fixed trace, every gap in the longitudinal projection of its full admissible set has a witness using at most three transverse half-plane constraints. These constraints can come from different poses.

## The slice at a corner

In lower-elbow coordinates write the material point as $(s,v)$, with $s$ along the longitudinal axis and $v$ in its perpendicular plane. The axis is $(\cos\theta,\sin\theta,0)$ in world coordinates. A transverse unit world vector in the bending plane is $(-\sin\theta,\cos\theta,0)$. Its pullback to the material transverse plane is a unit vector $h$ depending on the roll. Write $u=h\cdot v$. At a fixed pose, let $(s_*,u_*)$ be the longitudinal and in-plane transverse coordinates of the inner corner $(0,1)$ in this planar representation. The two projected world coordinates are
$$
\begin{aligned}
x&=(s-s_*)\cos\theta-(u-u_*)\sin\theta,\\
y&=1+(s-s_*)\sin\theta+(u-u_*)\cos\theta.
\end{aligned}
$$
For $0<\theta<\pi/2$, the reentrant clause $x\ge0$ or $y\le1$ is exactly the following single half-plane in a section of fixed $s$.
$$
 h\cdot v\le u_*+\max\{(s-s_*)\cot\theta,-(s-s_*)\tan\theta\}.
$$
The two alternatives are upper bounds on the same coordinate. The larger bound is the $x$ clause for $s\ge s_*$ and the $y$ clause for $s\le s_*$. The two outer planar walls supply the lower bound
$$
 h\cdot v\ge u_*+\max\{(s-s_*)\cot\theta-\csc\theta,
                         -(s-s_*)\tan\theta-\sec\theta\}.
$$
All other limits of the phased corridor cut ordinary affine half-planes. At $\theta=0$ or $\theta=\pi/2$ one of the reentrant alternatives is constant on the entire section, so the section still has a convex mask. The upper-phase formula follows in reflected elbow coordinates, reversing the sign of the material longitudinal parameter if necessary. The middle tube has a convex mask on every section.

At each material level every permitted pose thus accepts a convex set of transverse points. A point in the convexified section is a convex combination of at most three original points at that same level. Rigid poses preserve those combinations, including the entrance and exit placements. Compactness of the convexified solid follows by taking convergent subsequences of the three witnesses and their weights. It remains connected because it is the union of the original connected body and the convex hulls of its sections, each meeting the original body.

The yaw-quadrant hypothesis is material to the argument. If the two longitudinal components have opposite signs, the two alternatives on a fixed section can cut opposite ends of a forbidden open interval in the $h$ coordinate. Filling both sides then need not preserve passage.

## Projected gaps

Let $E$ be the swept intersection in a fixed compact material block whose transverse section is a rectangle. Use the exact at-equality wall convention at the two axis yaws. Let $I$ be the projection of $E$ onto its longitudinal axis. Every connected component of $E$ is the inverse image of one connected component of $I$. Indeed the inverse image of a compact interval contained in $I$ is compact, and its fibers are nonempty and convex. A separation would project to two disjoint nonempty compact sets covering the interval, since a fiber cannot meet both parts. Conversely a connected set cannot project across a missing longitudinal level. This also handles singleton components.

A particular level $s$ in the material block is missing exactly when its planar system of half-planes is inconsistent. Even for an infinite compact trace a finite subfamily suffices to prove inconsistency, by the finite intersection property inside the compact transverse rectangle. Planar Helly then reduces the witness to at most three half-planes, allowing sides of the rectangle among them. Equivalently, the witness has nonnegative coefficients $\lambda_i$, with
$$
\sum_i\lambda_i n_i=0,\qquad \sum_i\lambda_i b_i(s)<0
$$
for half-planes $n_i\cdot v\le b_i(s)$, by the finite linear alternative. At an axis yaw a constant constraint that fails throughout the section can itself be used as a half-plane with zero normal. This test is independent of how many times the trace visits a given yaw.

On any interval avoiding the fixed longitudinal thresholds of the axis-yaw clauses in such a witness, each $b_i(s)$ is affine or the maximum of two affine functions. Thus the same coefficients give an interval of excluded levels wherever their weighted sum is strictly negative. The union of all the excluded levels is exact. For a finite rational trace sample, cutting at its finitely many corner levels makes the mask on each open longitudinal strip a rational polyhedron. At a cutting plane, apply the original clauses to retain any contact that joins adjacent strips. Integrating polygons in these strips computes the finite-sample volumes with rational arithmetic.

For the convexification of a certified union of rectangular cells, the volume has a simpler exact form. In each open longitudinal lattice slab its section is the convex hull of the planar union of the corresponding transverse rectangles. Sum the polygon areas times the longitudinal mesh width. The cutting planes have zero volume and can carry connections. This supplies a way to strengthen a lower certificate without rerunning its time enclosures when the certified motion satisfies the yaw-quadrant hypothesis. The [current planar-axis motion](SUPPORT.md#a-continuous-motion-with-a-planar-longitudinal-axis) allows small yaw excursions outside that quadrant. Applying convexification to that motion requires checking those poses separately or certifying a modified motion.

## Filling selected directions in spatial turns

Let $B$ follow a fixed continuous passage, and choose a family of nonzero material directions. For every pose and each reentrant clause, require one of the following conditions. One branch holds on all of $B$, or the two signed affine wall functions of that clause have slopes of the same weak sign along every chosen direction. Different clauses and poses may use different conditions. Then there is a compact connected enlargement following the same passage whose intersection with each line parallel to a chosen direction is an interval, a point, or empty.

To prove this, intersect $\operatorname{conv} B$ with the full feasible material mask of the trace. A branch holding on all of $B$ also holds on $\operatorname{conv} B$. In the other case, along any chosen line the two alternatives are both increasing or both decreasing, with a constant allowed. Their union on that line is an interval because a satisfying lower endpoint in the increasing case, or upper endpoint in the decreasing case, supplies a branch throughout the segment. Outer walls and the convex material block also give intervals. Thus the intersection has the required line property and contains $B$. [Lean line inequality](../Motion.lean)

Take the intersection of all closed subsets of $\operatorname{conv} B$ that contain $B$ and have this line property. The intersection is the smallest such set and lies in the feasible mask just constructed. Its connected component containing $B$ has the line property as well. Indeed the segment joining two points of the component along a chosen line lies in the set and meets that component, so it stays in the component. Minimality then makes this component the whole set. The resulting enlargement is compact and follows every pose of the original path. This argument accommodates a whole family of directions at once.

### A pitch margin during the turn

At a lower-elbow pose let the carried longitudinal axis be $(\kappa\cos\theta,\kappa\sin\theta,p)$ with $\kappa^2+p^2=1$ and $0<\theta<\pi/2$. In the material transverse plane use unit vectors $h,n$ along the projected in-plane direction and the projected perpendicular slab normal, respectively. For a transverse direction $u$ the world $x,y$ slopes are
$$
 -\sin\theta\,h\cdot u-p\cos\theta\,n\cdot u,\qquad
  \cos\theta\,h\cdot u-p\sin\theta\,n\cdot u .
$$
They have opposite weak signs whenever
$$
 |p|\,|n\cdot u|\le\min(\tan\theta,\cot\theta)\,|h\cdot u| .
$$
This is precisely the weak same-sign condition for the two signed wall functions $x$ and $1-y$. The reflected upper elbow has the same criterion.

In particular suppose that $|p|\le p_*$ and the smaller-to-larger absolute ratio of the two material-square components of $h$ is at most $r<1$. For either material square diagonal direction $u$,
$$
 \frac{|n\cdot u|}{|h\cdot u|}\le\frac{1+r}{1-r}.
$$
Indeed the least absolute component in the denominator uses the difference of the absolute components of $h$, while the numerator is bounded by their sum. Both diagonal directions are therefore valid whenever $\min(\tan\theta,\cot\theta)\ge p_*(1+r)/(1-r)$. It suffices that outside this yaw range the reentrant tests hold on the whole body through single branches. For example, the simultaneous filling uses the yaw range with $\min(\tan\theta,\cot\theta)\ge7/30$ at $p_*=1/10,r=2/5$. The condition applies separately to each reentrant test. This extends directional filling to spatial turns with nonzero pitch, while the pure planar-axis setting allows every transverse direction.

### Slanted directions when the axis stays in the bending plane

For $p=0$, let a material direction have longitudinal component $a>0$ and transverse part $u$. Write $b=h\cdot u$. The signed wall slopes are $a\cos\theta-b\sin\theta$ and $-a\sin\theta-b\cos\theta$. For $0<\theta<\pi/2$ and $b>0$, the second is negative. Both slopes have the same weak sign precisely when $\tan\theta\ge a/b$. If $b<0$, the first is positive. The condition is then $\cot\theta\ge a/|b|$. At the two ends evaluate the given signed slopes directly. Thus the exceptional yaw range lies at only one end of the quadrant for a fixed sign of $b$. If its poses put the entire body in a single branch of the reentrant clause, the slanted direction can be filled across the turn. A sign change of $b$ is allowed if its exceptional poses meet the same single-branch requirement.

This gives a direct whole-path test for adding segments between distinct longitudinal stations. It uses the roll to choose the sign of $b$ in each phase, and uses actual one-arm confinement near the corresponding seam. The same test in the reflected upper coordinates applies to the other bend.

## Solid interpolation between certified endpoint polygons

At two consecutive material stations $s_0,s_1$, take transverse polygons $P_0,P_1$. For every time subinterval, certify the required individual walls and choose one branch of the reentrant clause for the whole slab from $s_0$ through $s_1$. The chosen branch may depend on the time subinterval and on the slab. Check every retained affine wall control against the vertices of both endpoint polygons at their respective stations. Every convex combination of those vertices then satisfies the same affine inequalities. The Bernstein argument puts the entire hull of the two polygons inside the corridor for the whole trajectory. This allows the polygons to expand, shrink and shift between stations. [Whole-interval wall certificate](../GAP_FOUR.md#whole-cell-certificate)

At relative station $t$ its section is $(1-t)P_0+tP_1$. The area is quadratic in $t$ by the mixed-area formula for planar convex polygons. Integrating the quadratic over the slab gives

$$
\frac{s_1-s_0}{6}\bigl(|P_0|+|P_1|+|P_0+P_1|\bigr).
$$

The three areas can be calculated exactly from rational vertices by the shoelace formula. The Minkowski sum polygon is the convex hull of their pairwise sums. At a shared station, the convex hull of the incident end polygons joins the two solids in one transverse slice. The positive-quadrant slice proof preserves this join, and outside the quadrant a certified whole arm is convex. Such joins have zero volume and make any finite run of nonempty slabs a compact connected body.

### Different branches at the two endpoint sections

Let $f_j,g_j$ be the normalized lower wall controls of the two branches on a fixed time subinterval, indexed by the same Bernstein coefficient $j$. Obtain them with the common positive denominator, keeping the index correspondence. At a material interpolation fraction $s$, the signed combination $k(1-s)f+s g$ with fixed $k>0$ suffices to validate the clause. Its Bernstein control for the time parameter at points $p=(1-s)p_0+s p_1$ is bounded below by

$$
A_j(1-s)^2+B_j s(1-s)+C_j s^2 ,
$$

where

$$
A_j=k\min_{P_0} f_j,\qquad
B_j=k\min_{P_1} f_j+\min_{P_0} g_j,\qquad
C_j=\min_{P_1} g_j.
$$

Each minimum includes the polygon's material station. It suffices to check $A_j,C_j\ge0$ and either $B_j\ge0$ or $B_j^2\le4A_jC_j$ for every $j$. Indeed the negative-middle-coefficient case follows by comparison with $(\sqrt{A_j}(1-s)-\sqrt{C_j}s)^2$. All these comparisons are rational for rational vertices, controls and $k$. At a fixed material fraction the weights $k(1-s),s$ are independent of the time-control index, so summing the controls verifies the same combination at every time in the subinterval. A nonnegative combination implies at least one signed wall is nonnegative. [Lean scalar certificate](../Motion.lean)

For a single time-independent pair, take $f(p_0)=g(p_1)=1$ and $f(p_1)=g(p_0)=-1/2$. With $k=1$ the coefficients are $A=C=1$ and $B=-1$. This certifies the complete interpolated segment while the two endpoints use different branches.

### Different branches within one transverse polygon

For a slab with a constant transverse polygon $P$, there is also a certificate that permits different branches at different transverse vertices. Fix a time subinterval in the yaw quadrant. Let $Q_f$ consist of transverse points satisfying all controls of the first branch at both longitudinal ends of the slab, and define $Q_g$ using the second branch. Intersect each with the material square. These are convex polygons. Every point of their union satisfies its assigned branch for every station in the slab and every time in the subinterval. At each such station and time, the reentrant condition is convex in the transverse coordinates. Thus every point of $\operatorname{conv}(Q_f\cup Q_g)$ satisfies the clause there.

It suffices to check that $P$ is inside this convex hull, along with the individual-wall controls at the two slab ends. An inner polygon for the hull can be specified by rational vertices. Check each of its witnesses in $Q_f$ or $Q_g$ and certify $P$ inside their hull by oriented edge tests. Outside the yaw quadrant use the already certified whole-arm constraints. The volume is the ordinary prism volume, and consecutive prisms join by the transverse hull argument above.

On the same longitudinal mesh and time subdivision, a whole rectangular cell in the earlier lower certificate projects to a rectangle in $Q_f$ or $Q_g$ for each time interval. The hull of all such accepted transverse rectangles is therefore inside the intersection of these per-interval convex hulls. This relates the exact polygon reduction to the prior cell construction.

## Union in one exact lattice slab

In the saved material coordinates $(s,v,w)$ use the closed slab $1\le s\le1+1/32768$. The [stored column coordinates](slab-columns.txt) give 672 pairs $(v,w)$ with denominator $2^{24}$. For each pair take the entire closed column segment over the indicated slab. The original record clause stream certifies each segment by checking its minimum for each affine row at the appropriate longitudinal endpoint. Different segments can satisfy different branches. At each fixed station their transverse hull follows the path by the quadrant slice proof and the certified single arms at the exceptional yaws. [Original motion and time controls](../GAP_FOUR.md#whole-cell-certificate)

The [one-slab verifier](slab_union.cpp) also reconstructs the exact old lattice hull there. For each transverse $v$-grid interval, an affine row tests a $w$-index interval after substituting the minimizing $s,v,w$ endpoints of a cell. A binary clause accepts the union of its two index intervals. Intersect these sets over all clauses, retaining the bottom and top vertices of the surviving cells in that transverse column. Their convex hull is the old section. This counts the specified slab directly from the frozen exact clauses.

Take the hull of the old polygon with the new certified transverse points. The resulting prism is compact, contains the old part of the slab, and follows the same continuous motion. Its union with the previous solid is connected by that common part. The existing 48 additional prisms have interiors in other longitudinal slabs. This can be checked by verifying that none of their pairs $s_0,s_f$ in [face-extension.txt](face-extension.txt) bounds this slab. The old and new doubled areas in units of $2^{-48}$ are $479810291761152$ and $479816076317794$. Thus the exact positive volume gain is

$$
\frac{5784556642}{2^{64}}=\frac{2892278321}{9223372036854775808}.
$$

Together with the 48 earlier prisms the passing body has volume

$$
\frac{153174976355110146203344808201819}{81129638414606681695789005144064}
=1.888027351635926084\ldots .
$$

The original phase translation applies unchanged for every $M\ge3$. [Earlier prisms](FACE_EXTENSION.md) · [Continuous transfer](../GAP_FOUR.md#one-solid-for-every-mge3) · [Lean volume arithmetic](../Motion.lean)

~~~sh
sofa_slab_dir=$(mktemp -d)
python3 results/orourke-3d-sofa/variational/planar_axis.py \
  --motion results/orourke-3d-sofa/variational/planar-axis-refined-motion.txt \
  --subdivisions 128 --single-arm > "$sofa_slab_dir/clauses"
shasum -a 256 "$sofa_slab_dir/clauses"
c++ -O3 -std=c++17 results/orourke-3d-sofa/variational/slab_union.cpp -o "$sofa_slab_dir/check"
"$sofa_slab_dir/check" results/orourke-3d-sofa/variational/slab-columns.txt < "$sofa_slab_dir/clauses"
python3 - <<'PY'
from pathlib import Path
prisms = Path("results/orourke-3d-sofa/variational/face-extension.txt")
for line in prisms.read_text().splitlines()[1:]:
    lo, hi = sorted(map(int, line.split()[3:5]))
    assert hi <= 2**30 or lo >= 2**30 + 2**15
PY
~~~

The clause digest is 32bc59b45b252e77a8e34b49c9f9bd622c1cd787591509bdb9aa1812a374ed1b. The checker prints the following integer counts.

~~~text
columns 672
cells 14293277
old_twice_area 479810291761152
new_twice_area 479816076317794
gain_numerator 5784556642
~~~

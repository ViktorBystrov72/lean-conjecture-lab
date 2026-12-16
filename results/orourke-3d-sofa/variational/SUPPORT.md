# Prescribed orientations: outer-wall contacts and attainment

Fix two continuous paths of rotations, meeting at a common rotation. The first path executes the first bend and the second executes the other. Translations are free, with a straight middle transfer allowed at their common rotation. For this class the translations can be eliminated **at every time**, the remaining constraints use at most three points at a time, and a largest-volume compact connected body exists for each feasible pair of prescribed rotation paths. This statement concerns phased paths; the [orientation theorem](../extremal/ORIENTATIONS.md) treats a pose in the full two-elbow corridor.

Use the same lower and upper elbow regions as the [continuous lower certificate](../GAP_FOUR.md#one-solid-for-every-mge3). In the first phase the body stays in $x\le1$, $0\le y\le5$, $0\le z\le1$, with $x\ge0$ or $y\le1$. In the second it stays in $0\le x\le1$, $1\le y\le6$, $z\ge0$, with $y\ge5$ or $z\le1$. These fixed regions describe a subclass of passages of $K_4$ and yield passages at every $M\ge3$ by transfer. The theorem permits nonmonotone rotations and arbitrary spatial tilts inside each phase.

### Testing a shape and constructing its motion

Given a nonempty compact material set $B$ and a prescribed current rotation $R$, let $x_\pm,y_\pm,z_\pm$ denote the maximum and minimum coordinates in $RB$. For a coordinate $a$ let $w_a=a_+-a_-$. In the lower phase feasibility of a translation is equivalent to
$$
w_y\le5,\qquad w_z\le1,\qquad
\forall p\in RB:\quad x_+-p_x\le1\ \lor\ p_y-y_-\le1.
$$
When these hold, a translation is
$$
b_{\rm low}=(1-x_+,\ -y_-,\ (1-z_+-z_-)/2).
$$
Indeed the two disjuncts are exactly the inner-corner wall tests in this placement. Relative to any feasible placement, pushing as far right and down in $y$ as the outer walls allow only relaxes the respective inner-corner tests; centering in $z$ fits whenever $w_z\le1$.

In the upper phase the corresponding conditions and placement are
$$
w_x\le1,\qquad w_y\le5,\qquad
\forall p\in RB:\quad y_+-p_y\le1\ \lor\ p_z-z_-\le1,
\qquad
b_{\rm up}=((1-x_+-x_-)/2,\ 6-y_+,\ -z_-).
$$
The proof pushes up in $y$ and down in $z$. A failed disjunction in either phase is witnessed by $p$ and the two support points attaining the displayed extrema. There is no choice of a translation branch as the rotation varies.

Coordinate extrema of a compact body depend continuously on the rotation. The displayed formulas therefore give genuine continuous pose paths. At the common rotation both transverse spans $w_x,w_z$ are at most one. Each of the two placements has its full $x,z$ ranges in $[0,1]$ and its $y$ range in $[0,6]$. Interpolating the two translations at this rotation takes the whole body through the straight square tube. For $M\ge3$, shift the upper path by $(M-4)e_y$ and interpolate to that shifted endpoint: the lower placement has $y\le5\le M+2$, and the upper placement had $1\le y\le6$. The first rotation must satisfy $w_y,w_z\le1$, the last $w_x,w_y\le1$. At the first placement the full body can be brought from the entrance by an axial translation; at the last it can be translated arbitrarily far into the exit. All statements include these endpoints.

### A maximizing body for prescribed rotation paths

Anchor one point of each candidate at the material origin. Translation of material coordinates preserves all the tests. A feasible body passes through $K_4$, so by the [diameter theorem](../upper/SEPARATION.md) it is contained in a common closed ball of radius six. For a Hausdorff-convergent sequence of these compact connected sets the limit remains nonempty and connected. At each prescribed rotation the extrema converge, and each point of the limit is a limit of material points of the approximants. The inequalities above are closed, including their disjunctions. Thus the very same two orientation paths admit the limit body, with the continuous translations just constructed. The endpoint widths pass to the limit as well. Upper semicontinuity of volume gives a maximizer when the phase class has positive supremum. All dependence on the time parameter is covered without compactness assumptions on velocities or a parametrization of a boundary.

We can express the reduced problem using only convex support sets as free shape parameters. Take a nonempty compact convex $H$ within the common material ball, with the required phase widths and endpoint widths. Use its coordinate extrema at every rotation to form the translations above. Intersect $H$ with the inverse elbow along both paths and choose a largest connected component. The endpoints and the middle transfer work for that component since they work by the widths of $H$. Conversely, for $H=\operatorname{conv} B$, a feasible $B$ shares all of its extrema with $H$ and lies in a single component of the intersection. Its volume is bounded by that of a largest component. A largest component exists when the intersection has positive volume: its boundary has measure zero by the [cone argument](CARVE.md) applied to the elbow cuts and the convex support set (each boundary point of a full-dimensional compact convex set has a supporting plane). Each positive-volume component then has nonempty interior; there are at most countably many of those, and their volumes sum to at most the bounded total. In general one can also choose a largest component directly by Hausdorff compactness and volume upper semicontinuity. This proves equality of the reduced supremum with the phased problem for the given rotations. At a maximizer replacing the body by its entire component preserves feasibility.

In particular, for any **already passing** phased body, using its supporting coordinates and then filling its containing component gives a new passing body that contains the original one. This is an analytic motion update. Replacing the support functions by samples and linearly reinterpolating produces a different motion, for which the full-time lower certificate must be run again.

### The checked motion update

Take the twice-smoothed path in [motion.txt](../motion.txt) with 128 time subdivisions and the accepted inner voxels of side $1/2048$. Compute the six exact support coordinates of that union at every rotation knot. For a fixed transverse cell column only the first and last longitudinal indices can realize an extremum. Computing a planar convex hull at each transverse level further reduces the number of necessary support evaluations.

Number knots $i=0,\ldots,511$. For $i<210$ use the canonical lower translation above and weight $\lambda=\max(0,\min(1,(i-50)/25,(210-i)/25))$. For $i\ge210$ use the upper translation with $\lambda=\max(0,\min(1,(i-210)/25,(460-i)/25))$. Interpolate each old knot translation towards the indicated support placement with weight $\lambda$, round to millionths (ties to even), and keep the original quaternion. Fading at the ends and the joining knot preserves the original placement there. Adjacent translation knots are then joined linearly, so a fresh certificate is required. From the repository root the following command regenerates every integer in the stored motion:

```sh
python3 results/orourke-3d-sofa/variational/support_knots.py --grid 2048 --subdivisions 128 | cmp results/orourke-3d-sofa/variational/support-motion.txt -
```

The motion SHA-256 is `dc9d2d8cdb7fa80eca53f899cedb04ebf07e21b3214dd37aff788e8b0c1e68d2`. Its 256-subdivision clause file has SHA-256 `a8764e1250a80cf2bacbb2501490d2a9211b1768ec1f2c1d52dc6869bdf73672`. All 784,136 distinct clauses were independently reconstructed. With 256 subdivisions the fine grid gives a single face-connected solid of volume $1037178769323/549755813888$. Compare the [outer certificate for every body moving along the earlier seed path](CARVE.md#how-much-could-the-saved-trajectory-still-carry). On the common denominator the new lower numerator exceeds the old upper numerator by **671,227,424**. This certifies a genuine gain from moving the knot translations, independently of the amount of material missed by either inner voxel count.

Doubling the time subdivisions to 512, at the same spatial grid and with the same trajectory, gives one face-connected solid with
$$
1037314178446/549755813888=1.8868634987411497\ldots.
$$
This is an increase of $135409123/549755813888$. Both integer counters give exactly this count, and the independent coefficient audit reconstructs all 1,565,887 clauses. The clause file SHA-256 is `38c40013391bafd4079714e3bfabaf545b33ec4ad7652570d832adc1cc197cd4`. Use `check.py --case time-refined` to reconstruct it.

Retaining the individual Bernstein controls with 128 time subdivisions gives a still larger face-connected body on grid 8192:
$$
1037455734298/549755813888=1.8871209873359476\ldots.
$$
Both counters give this count and one component. The independent coefficient audit reconstructs all 1,493,348 binary and singleton clauses. The clause file SHA-256 is `0a44e39d2950d463848111825343909d12fdbf7f5337cc4b0a7264a6c8d8b91e`. Use `check.py --case previous-record` to reproduce this body with the same quaternion and translation trajectory.

Applying the outer test to this **updated** motion at 32 subdivisions and grid 8192 gives $1038507112769/549755813888=1.8890334336338\ldots$. Thus even on the new motion the remaining room above the certified connected body is at most $0.001912447$. Reaching 1.89 requires a further change of trajectory. The outer test checks necessary poses, enumerates the full endpoint-compatible material block, and permits disconnected bodies.

```sh
python3 results/orourke-3d-sofa/variational/path_cap.py --motion results/orourke-3d-sofa/variational/support-motion.txt --grid 8192 --subdivisions 32
```

## Using certified slack for a second translation update

For the saved support-guided path, let $E$ be the material that fits throughout both phases in the block $[-4,0]\times[0,1]^2$. Run the [outer test](CARVE.md#how-much-could-the-saved-trajectory-still-carry) with grid 2048 and 16 pose subdivisions to cover $E$ with a finite union $Q$ of closed cubes. This includes every previously accepted whole cell. Use the extrema of $Q$ to find safe wall motion over entire time intervals.

During the lower phase move towards increasing $x$ and decreasing $y$. Their protected outer walls are $x\le1$ and $y\ge0$. During the upper phase move towards increasing $y$ and decreasing $z$, with protected walls $y\le6$ and $z\ge0$. The other signed wall distances are unchanged or increased. At each segment and protected wall, compute the minimum over $Q$ of the old cubic Bernstein controls of its signed distance, normalized by the corresponding positive denominator controls. Coefficient rounding gives a lower bound for this minimum. The extrema are exact on the cubical mask because a linear function on a column of cells reaches its extremum at a longitudinal end with one of the four transverse corners. The per-level planar hull preserves all these extrema.

For each segment, take its budget to be the positive part of this minimum minus $10/2^{24}$, rounded down to millionths. At each knot take the smaller of its two neighboring budgets for that wall. Set the corrections to zero at the entrance, phase junction and exit. Between knots interpolate each correction linearly. If a segment has a nonzero correction, every cubic normalized control of the displacement is a convex combination of its endpoint corrections. The old normalized controls therefore exceed the modified displacement by at least $10/2^{24}$ on $Q$. Further subdivision forms convex combinations of these normalized controls, preserving the margin. Finally the renewed coefficient rounding loses less than $7/2^{24}$ on the material block, including all of a cell's boundary. Thus every previous cell still passes the protected wall tests. For the other walls, the Bernstein controls only increase when the corresponding correction is active. Each earlier certified cell still meets every new clause for the whole path. The updated motion can also carry newly certified material.

The [generation script](safe_support.py) uses the earlier affine-clause and column code and a small [integer support calculation](support_extrema.cpp). It writes the updated knots to standard output. The two end translations and all rotations are those of the previous motion. The three-dimensional clearance and straight transfer follow from the same phase inequalities, so the supported clear lengths remain $M\ge3$.

At the previous grid and time resolution both counters give 1,037,470,204,495 cells in one face-connected component. This is an increase of 14,470,197 cells or $0.0000263211350102\ldots$ in volume. The independent audit reconstructs all 1,522,149 clauses on the 65,408 time subintervals. The knot file SHA-256 is `5d961a4762db637da3c4eeb6b67c0c9919c46265ea180479e5468208e03a727f`. The clause file SHA-256 is `1e76fef46b910f16530426f293a50eae93add7f7d08c0f93afdc6e6114d1c6d4`. [Control and rounding lemmas in Lean](../Motion.lean)

```sh
python3 results/orourke-3d-sofa/variational/safe_support.py | cmp results/orourke-3d-sofa/variational/safe-support-motion.txt -
python3 results/orourke-3d-sofa/check.py --case safe-support --both
```

### A strict increase for the prescribed paths themselves

The new path also increases the exact largest connected volume of these two prescribed phased motions. The material point
$$
p=(-11571,65287,34811)/65536
$$
lies in the interior of the accepted new cell with stored indices $(1446,8160,4351)$ at grid 8192. At the old pose seven eighths of the way through segment 58, counted from zero, it has $x<-0.0042$ and $y-1>0.00000642$. These are strict rational comparisons. The cube of radius $2^{-19}$ in the maximum norm about $p$ lies inside the accepted cell. In the old pose every point of that cube violates both lower inner walls, since each affected coordinate can change by at most $3\cdot2^{-19}$. [Exact witness checker](check_gain.py)

The entire old admissible set in the material block fits the new phased motion by the protected wall margins. Its component containing the old lattice witness is the largest one in volume. The old outer certificate bounds the total volume of all components, and the old lattice witness accounts for more than half that bound. The new lattice witness contains the old witness and is connected. Its union with this largest old component is therefore connected, follows the new continuous motion, and contains the cube just exhibited outside the old admissible set. The exact largest connected volume for the updated phased motion increases by at least $2^{-54}$. This comparison measures the change of the motion independently of the change in the certified lattice count.

```sh
python3 results/orourke-3d-sofa/variational/check_gain.py
```

## Exact volume of finite pose masks as translations vary

Fix finitely many rotation matrices and a bounded rectangular material block. Let the translations at the selected poses be affine functions of a parameter vector $t$. The volume of material in the block meeting every sampled pose is continuous and piecewise polynomial of degree at most three in $t$, with a finite polyhedral partition. For rational rotation matrices and affine data, its maximum on any compact rational polyhedral parameter set is a real algebraic number.

To see this, take the arrangement of the material block planes and every pulled-back wall plane. Each has constant normal and an affine offset. For every triple of linearly independent normals the three planes intersect at a material point affine in $t$. Partition the parameter space by the zero sets of the signed distances of these candidate vertices to all arrangement planes. Include the coordinate equalities between candidate vertices to identify coinciding vertices. These are affine equations. On the relative interior of each part, the feasible vertices and their face incidences are fixed in each convex sign region of the arrangement. A triangulation chosen from its face lattice and a fixed vertex order therefore uses the same triples and quadruples of vertices throughout that part. In dimension three the tetrahedron determinants are cubic polynomials in $t$ and have constant signs on that part. Whether a sign region satisfies the Boolean clauses is also fixed. Summing the volumes of its tetrahedra gives the claimed polynomial for the total admissible volume, with lower-dimensional material regions contributing zero. Continuity follows by dominated convergence, since for almost every point in the block none of the finitely many wall equations is tight at the limiting parameter. The algebraic maximum follows from real quantifier elimination on the finitely many polynomial pieces.

For a prescribed continuous rotation path and a bounded finite family of affine translation knots, this construction gives a convergent sequence of outer optima for the total material volume. Each family has a common modulus of continuity in the material-pose metric because the translations interpolate linearly between the bounded knots. Sample every time interval in a mesh tending to zero. The [uniform trace estimate](CARVE.md#quantitative-comparison-of-traces) bounds the discrepancy between sampled and continuous volume uniformly over the translation parameters. Thus the optimized sampled volumes converge to the optimized continuous volume. Connected-component selection requires the separate connectivity argument used in the lower certificate.

One may keep connectedness in the sampled upper optima as well. On a parameter stratum retain the admissible arrangement faces of every dimension. Their incidences determine the connected components, including contacts along an edge or at a vertex. The volume of each component is the sum of the polynomial volumes of its admissible three-dimensional cells. For compact rational polyhedral parameter sets this again gives a real algebraic maximum at each finite stage. More generally, rational rotations depending on finitely many quaternion knot parameters give semialgebraic strata and rational volume formulas on them. The same conclusion applies on compact semialgebraic parameter sets defined over the rationals, with all quaternion denominators positive.

For a family compact in the uniform pose metric and admitting a complete passage, use nested finite pose times with dense union. Impose the entrance and exit conditions at every stage. At each stage take the largest connected material volume over motions in the family. These upper optima decrease to the largest connected volume for a complete motion in the family. Indeed, choose a uniformly converging subsequence of maximizing motions. The chosen compact connected bodies lie in the fixed material block, so a further subsequence converges in Hausdorff distance to a compact connected body. At each fixed sampled time, all sufficiently late bodies pass its test, and closedness gives the test for the limit body. Density and continuity give it at every time. Upper semicontinuity of volume bounds the limiting upper optimum by the volume of this completely admissible body. The reverse inequality follows by sampling any complete passage in the family. An exact count along a proposed continuous motion remains a lower certificate for this comparison.

Equivalently, along a material line the finite pose mask is a union of intervals cut out by the walls. While the active endpoints remain fixed, the derivative of a wall root along that line is minus the derivative of the wall offset divided by its longitudinal coefficient. Summing the signed root derivatives over the transverse square gives a way to test local translation changes. A sampled gradient is a source of candidate knots. The whole-interval certificate is required for any lower bound from those knots.

## Refining the rotations

The same root calculation can guide a rotation update. At a wall contact in a sampled pose with rotation $R$, a small angular velocity $\omega$ about a fixed material center $c$ moves a point $p$ by $\omega\times R(p-c)$ in world coordinates. The corresponding signed coordinate displacement gives the derivative of the wall equation at the root. Dividing it by the longitudinal coefficient, with a minus sign, gives the displacement of the root. An exposed upper endpoint contributes that derivative to the length of its interval and an exposed lower endpoint contributes its negative.

The [saved rotation update](rotation-refined-motion.txt) was chosen from these derivatives on a $224\times224$ transverse set of sample centers, with eight pose subdivisions per old knot segment. The center was $(-3/2,1/2,1/2)$. Neighboring knot contributions were smoothed within each phase and tapered to zero at the entrance, phase junction and exit. The new quaternion and translation knots were rounded to integers and checked with a fresh whole-interval certificate. Both counts give $1,037,498,191,891$ cubes in one face-connected component on the same grid, an increase of $27,987,396$ cubes over the safe translation update. The independent audit reconstructs all $1,520,732$ clauses on $65,408$ time intervals. The count uses the stored integer motion and is independent of the sampled derivative calculation.

The [second rotation update](rotation-second-motion.txt) uses the same procedure with a $256\times256$ transverse sample grid and sixteen pose subdivisions for selecting candidate changes. On the common cubic grid $1/4096$ the first and second rotation paths admit respectively $129,629,214,715$ and $129,635,729,132$ cells in one component. For the second path, the final certificate uses rectangular cells of side $1/131072$ in the longitudinal coordinate and $1/8192$ in each transverse coordinate. The two independent counts give $16,602,628,829,652$ cells in three components. The largest contains $16,602,628,829,650$, of volume $1.8875003695086434\ldots$. Refining only the longitudinal direction leaves the two-dimensional column grid unchanged. The independent audit checks all $1,521,277$ control clauses along the stored motion. [Reproduce the record](../GAP_FOUR.md#reproduce-the-count)

### Facet balance at a regular finite optimum

For a finite pose mask on a parameter stratum with fixed face incidences, suppose each moving boundary face has a single active wall. Orient its equation as $n_i\cdot x\le b_i$ on the admissible side, with unit normal $n_i$, and let $F_i$ be the face. Under a differentiable change of the sampled poses the first variation of the volume is
$$
\sum_i\int_{F_i}(\dot b_i-\dot n_i\cdot x)\,dA(x).
$$
To prove it, remove a thin strip around every face edge and compute the swept volume over the remaining face interior. The normal displacement to first order is $\dot b_i-\dot n_i\cdot x$. The original and perturbed arrangements differ only in strips of width $O(|t|)$ near their wall planes. Inside the region removed along the edges, these strips contribute $O(|t|\varepsilon+t^2)$ when the edge strip has width $\varepsilon$. Divide by $t$ and let $\varepsilon$ decrease to zero. Faces internal to the admissible mask contribute no net volume. A material block face held fixed has zero displacement.

Each independently varied sample translation at an interior optimum therefore gives a vector balance of the signed wall normals weighted by the areas of their exposed faces. Varying the rotation adds the corresponding moment balance, with the face centroid replacing $x$ in its affine integral. For affine knot variations the balances are weighted by the interpolation coefficients instead. These identities give exact stationarity tests for regular finite masks and justify comparing root derivatives along material lines. At an arrangement degeneracy the neighboring polynomial pieces determine the one-sided tests separately. The [continuous-trace variation](TRACE_VARIATION.md) gives the time-indexed balance under smooth boundary and linear-clearance hypotheses.

## A continuous motion with a planar longitudinal axis

There is a separate connected construction of volume
$$
\frac{2074531935054}{1099511627776}=1.8867758035903534\ldots
$$
in which the longitudinal material axis stays exactly in the bending plane throughout each elbow. Axial rotation is still allowed. The construction also works at every clear length $M\ge3$ by the same middle transfer.

The [factorized knots](planar-axis-motion.txt) store the three translations and two half-angle tangents in millionths. Within each segment the two tangents are interpolated linearly. If $R_j(a)$ denotes the rotation about axis $j$ with half-angle tangent $a$, the two phase rotations are $R_z(a)R_x(b)$ and $R_x(a)R_z(1)R_x(b)$. Their first columns lie respectively in the $xy$ and $yz$ planes. At the phase junction the lower value $a=1$ becomes the fixed $R_z(1)$ in the upper expression with its own $a=0$. The shared roll and translations give the same pose. At the entrance both tangents are zero, and at the exit the two upper tangents are one, giving the required exit orientation.

Each factor has sine and cosine numerators $2a$ and $1-a^2$ and denominator $1+a^2$, using its own tangent. The product has quartic denominator. Its matrix numerators are quartic, and multiplication of the denominator by a linear translation gives degree at most five. The [coefficient generator](planar_axis.py) multiplies the two quadratic Bernstein lists exactly, with each entry multiplied by its binomial coefficient. All quadratic denominator controls are positive on the retained subintervals, so the product and its elevation to degree five have positive controls. The existing wall proof applies with six controls per wall. The [independent audit](planar_axis_audit.py) reconstructs those coefficients from six exact Hamilton quaternion evaluations on each subinterval. [Quadratic identities checked in Lean](../Motion.lean)

The two integer counts at longitudinal grid 65536 and transverse grid 4096 give $2,074,531,935,055$ cells in two components. The larger contains $2,074,531,935,054$ cells. The phase regions and the final strong exit are the same as for the record motion. The streamlined rotation geometry gives a class in which the [transverse strip area formula](../upper/SLAB_REFINEMENT.md#transverse-area-during-an-axial-twist-in-an-elbow) can be applied directly.

```sh
python3 results/orourke-3d-sofa/check.py --case planar-axis --both
python3 results/orourke-3d-sofa/variational/planar_axis_audit.py
```

On the same spatial and temporal grids, adjusting the yaw and roll knots gives a single face-connected component of volume
$$
\frac{2074743629296}{1099511627776}=1.8869683383818483\ldots .
$$
The increase over the preceding planar-axis lattice certificate is $211694242/1099511627776$. The [refined knots](planar-axis-refined-motion.txt) retain the same phase geometry and the same junction and endpoints. Both integer counters give the stated numerator. The motion was selected using sampled root derivatives, then checked with the full Bernstein wall conditions. The continuous geometry of such planar-axis turns also permits [convexification of transverse sections](CONVEX_SECTIONS.md) when the yaw stays in its quadrant or a single arm is certified at the other yaws.

```sh
python3 results/orourke-3d-sofa/check.py --case planar-axis-refined --both
python3 results/orourke-3d-sofa/variational/planar_axis_audit.py --motion results/orourke-3d-sofa/variational/planar-axis-refined-motion.txt
```

## Height margins of the saved pose path

For the saved [refined pose path](planar-axis-refined-motion.txt), every compact body it carries through $K_4$ lies in the material block used for the construction. The two phase height restrictions also follow from the actual motion. In the notation $p=(-u,v,w)$, the initial identity rotation and entry placement give $v,w\in[0,1]$. The global wall $x\le1$ at knot 83 bounds $u$ below by $17/1000$. The global wall $z\ge0$ at knot 412 bounds $u$ above by $3271/1000$. Both are exact consequences of the original outer walls, without an assumption about which arm the body occupies at those two times.

On this smaller block the Bernstein wall controls give the following bounds at all times.

$$
y\le5-\frac{1298336209}{2097152000}\quad\text{in the lower phase},
\qquad
y\ge1+\frac{133069529}{1048576000}\quad\text{in the upper phase}.
$$

The first margin forces $z\le1$ during the lower phase, and the second forces $x\ge0$ during the upper phase, by the reentrant clauses of $K_4$. At the shared knot both hold, with $1\le y\le5$. The same joining translation used in the lower construction therefore extends every body carried by this saved pose path to every $M\ge3$. The certificate checks the affine bounds on the entire range of material coordinates and every time subinterval. [Height checker](phase_bounds.py) · [Joining translation](../GAP_FOUR.md#one-solid-for-every-mge3)

    python3 results/orourke-3d-sofa/variational/phase_bounds.py

The two phase height restrictions therefore preserve the entire admissible material mask for the saved $K_4$ trajectory. The extra single-arm certificates used to convexify at yaws outside the quadrant are separate. At transverse grid 256, longitudinal grid 2048 and 16 time subdivisions per segment, including or omitting those extra clauses gives the same 250,407,465 certified cells. This last comparison concerns that grid and certificate.

### A neighborhood of the recorded poses has diameter below four

The two bounding poses also constrain nearby motions. Use a material frame with the same entry orientation and transverse placement, with material coordinates $(s,v,w)=(-u,v,w)$. Suppose a motion has an $x$ row at one pose within $1/32$ of the affine $x$ row of knot 83 in each of its four coefficients. Suppose a pose has a $z$ row within the same tolerance of knot 412. At $s=1/10$ the exact first row exceeds one even after allowing this error on all $v,w\in[0,1]$. At $s=-18/5$ the exact second row is negative under the same error budget. Both perturbed axial coefficients are still positive, so the two physical outer walls force $-18/5<s<1/10$ throughout the carried material. The checks use only the two poses and the entry cross-section.

The resulting material diameter is below $\sqrt{(37/10)^2+2}<4$. Every finite or continuous placement of such a body in $K_4$ therefore lies in at least one of the two transverse unit slabs, since points in the two strict wings would have height separation at least four. This holds for arbitrary changes to the rest of the motion. [Affine margin checks](phase_bounds.py) · [Slab cover](../extremal/SLAB_COVER.md)

### Upper volume for the saved pose path

Every body carried by the saved pose path has volume at most $1038950685843/549755813888=1.889840288355\ldots<1.89$. This leaves less than $1813/10^6$ above the current lower construction on those poses.

Sample 32 equally spaced rational parameters in each knot segment, using the left endpoint in every subinterval. Evaluate the two rational rotation factors at each sample. The height-margin proof supplies the appropriate phase constraints for every carried body. Round each signed wall row outward on the nonnegative material block. Then increase its constant by the full variation of that rounded affine row across one material cell. A cell containing an admissible point now satisfies an entire relaxed wall alternative at each sample. The [column counter](../recount.cpp) counts all such possible cells at transverse grid 4096 and longitudinal grid 32768, allowing all components in the upper count. The result agrees with a separate generation of the stationary Bernstein rows using the opposite wall signs. [Exact sample verifier](planar_path_cap.py)

    python3 results/orourke-3d-sofa/variational/planar_path_cap.py

### Two trials with more axial clearance

The sampled lower-phase $y$ floor and upper-phase $z$ floor attain nearly the same axial limit, at knots 185 and 412 respectively. Raising just the last floor therefore leaves the first one in force.

At every lower knot with positive axial $y$ component $s_a$, write its current maximum transverse $y$ correction as $M_y$. Raise the $y$ translation by the positive part of $(17/5)s_a-M_y-T_y$, rounded up to millionths. At every upper knot with positive axial $z$ component $s_a$, do the same for $z$ using $M_z$ and $T_z$. One variant makes these floor shifts alone. The second also shifts the other in-plane coordinate by the change times $c_a/s_a$, rounded up to millionths, so that the displacement is approximately longitudinal. The rotations and the linear interpolation of the translations are preserved.

The two variant pose paths have exact sampled upper volumes $16054069246/8589934592$ and $16034204333/8589934592$ at transverse grid 1024, longitudinal grid 8192 and eight samples per segment. These bounds use the full corridor clauses at all samples and allow every connected component. The entry frame and the outer walls at the two axial markers again put every carried body inside the counted block. Both caps are below the achieved lower construction. The result concerns these specified floor shifts.

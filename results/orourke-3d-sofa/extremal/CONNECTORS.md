# Recovering volume with thin connectors

Fix a continuum of poses in $K_M$ including actual entry and exit placements. With the material block and the endpoint restrictions included, let $E$ be its full swept intersection and let $C$ be a connected component of $E$. Suppose $C$ is bounded. By [the exterior cone estimate](../variational/CARVE.md), $\partial C$ has three-dimensional measure zero.

Call two points of $C$ equivalent if they can be joined inside $C$ by a continuous path whose image is semialgebraic. Coefficients in semialgebraic descriptions may be arbitrary real numbers. Straight segments qualify, as do finite concatenations of semialgebraic arcs. The same relation results if one asks for a connected compact semialgebraic subset of $C$ containing the two points: such a set is semialgebraically path connected.

**Theorem.** The volume carried by every equivalence class is at most $V(M)$. Moreover the supremum of the volumes of the connected compact semialgebraic subsets of this particular $C$ is exactly
$$
 \max_D |D|,
$$
where $D$ ranges over the equivalence classes. In particular a single class carrying the volume of $C$ suffices for $V(M)\ge |C|$ even when eroding $C$ disconnects regions of positive volume.

**Proof.** Each connected component of the open set $\operatorname{int}C$ is open and polygonally connected, and therefore belongs to one class. There are at most countably many open components, since each contains a rational point. Every class differs from a union of these components by a subset of the Lebesgue-null boundary and is therefore measurable. Positive-mass classes are at most countable and their masses sum to $|C|$. If $|C|>0$ there is a largest such mass: only finitely many can exceed half the positive supremum. If $|C|=0$, a single point achieves zero for any nonempty component $C$.

Fix a positive-mass class $D$ and a tolerance $\varepsilon>0$. The union of finitely many closed rational cubes in $D\cap\operatorname{int}C$ has volume at least $|D|-\varepsilon$. Indeed that open set is the union of the closed rational cubes it contains, so increasing finite unions approximate its full measure. Choose a representative point in each cube. Join these finitely many points by semialgebraic paths in $C$, as guaranteed by membership in $D$; one may choose semialgebraic arcs in each connecting image. The resulting compact connected set $P$ is semialgebraic, lies in $C$ and contains all selected cubes. Its connecting arcs can be taken to have zero three-dimensional measure. Conversely every connected compact semialgebraic subset of $C$ is contained in one equivalence class.

The set of poses placing $P$ inside $K_M$ is semialgebraic by quantifier elimination. It contains the original connected pose continuum and its two endpoint witnesses. Thus a single connected component of the pose space contains both witnesses; it is path connected, which supplies an ordinary passage of $P$. Taking $\varepsilon\downarrow0$ proves both claims. This argument uses thin material only to join rigid pieces. All of the resulting material follows a single continuous path of rigid poses.

A useful special case is that a component $C$ with connected interior carries its full volume in one class. Another is a finite system of interior components connected by accessible point contacts or by specified boundary arcs with semialgebraic images joining points **inside** the relevant components. A point in both closures alone is insufficient without accessible paths to that point.

For a relaxed maximizing body at $K_4$, take the swept-intersection component containing it. This component follows the same relaxed continuum and has the maximizing volume $W(4)$. A hypothesized gap $W(4)>V(4)$ requires at least two positive-volume equivalence classes in that component, and every such class misses at least $W(4)-V(4)$ of its volume. Otherwise semialgebraic material inside the limiting body would yield arbitrarily close ordinary passages. This is independent of the [four-point height contact obstruction](BRIDGE.md) and the [deformation equilibrium conditions](STRESS.md).

## Why a boundary-area estimate alone is insufficient

For a general compact set, even path connectedness and a boundary covered by finitely many Lipschitz graphs allow these classes to split. In the plane $z=0$, take the graph $y=x^2\sin(1/x)$ for $0<x\le1$, extended by $y(0)=0$. Attach solid balls at its two endpoints, with the first ball in $x\le0$ tangent at $x=0$ and the other in $x\ge1$ tangent at $x=1$. The resulting body is path connected and its boundary belongs to finitely many Lipschitz graphs: use charts on the two spheres and the plane containing the graph.

A connected subset meeting both ball interiors has every intermediate $x$ value, hence contains the graph for $0<x<1$. A semialgebraic such subset would have a semialgebraic intersection with the line $y=z=0$ restricted to $0<x<1$. This intersection would be the infinite sequence of isolated zeros of $\sin(1/x)$, contradicting the finite-component property on a line. The example illustrates the limitation of finite Lipschitz covers; it is not claimed to be a swept intersection in the corridor.

## A geometric separator required by a gap

In the swept-intersection setting one can locate the possible obstruction more precisely. Write each material-coordinate wall as a normalized affine form $L(v)\ge0$ with inward unit gradient. Its coefficients depend continuously on the pose. Single outer walls are singleton clauses, and a reentrant wall has two alternatives $L_1\ge0$ or $L_2\ge0$. Static material and endpoint restrictions add only singleton clauses.

At $p\in C$, collect the following inward normals in $N(p)$ over all poses and fixed constraints:

* the gradient of every tight singleton;
* the gradient of $L_j$ in a two-wall clause whenever $L_j(p)=0$ and the other branch has value at most zero.

Thus both gradients are included at a reentrant edge. A tight plane with the other branch strictly satisfied requires no normal. The indexed wall families are compact. Consequently $N(p)$ is compact, and if $p_i\to p$, $n_i\in N(p_i)$ and $n_i\to n$, then $n\in N(p)$.

Let $T$ be the set of points of $C$ whose posed image meets a reentrant edge for at least one pose, so both alternatives of its corresponding clause vanish. Define
$$
 S=\{p\in T:0\in\operatorname{conv}N(p)\}.
$$
Both $T$ and $S$ are closed in $C$. For $T$ take a limit of witnessing poses on the compact trace. For $S$ use Carathéodory's theorem to give each point at most four witnessing normals with convex weights, and pass to subsequences. We use the convention that the convex hull of the empty set is empty. Every point of $T$ is on the boundary of $E$, because the corresponding forbidden open wedge accumulates there. Thus $S$ has zero volume by the cone estimate.

**Local connection lemma.** For every $p\in C\setminus S$, all sufficiently close points of $C$ can be joined to $p$ inside $C$ by at most two segments.

If $p\notin T$, then, over all the reentrant clauses, $\max(|L_1(p)|,|L_2(p)|)$ has positive minimum. Choose a ball so small that for each clause a branch attaining that maximum keeps its sign throughout the ball. A positive branch makes the clause automatic there, and a negative branch reduces it to the other closed half-space. Hence $E$ intersected with this ball is convex. It is contained in $C$ since it is connected and meets $C$.

For the remaining case, $p\in T\setminus S$. Strict separation of compact $\operatorname{conv}N(p)$ from zero supplies a direction $d$ and $\kappa>0$ such that $d\cdot n>2\kappa$ for every $n\in N(p)$. For all sufficiently small $h>0$, set $b_h=p+hd$. We claim that for every $q\in E$ with $|q-p|\le\kappa h$ and every clause, there is a single branch satisfied by both $q$ and $b_h$.

Otherwise take $h_i\downarrow0$, points $q_i$ and offending clauses, with a convergent subsequence of the associated poses and a fixed clause type. A strictly positive branch at $p$ for the limiting clause would remain positive at both $q_i$ and $b_{h_i}$. Thus all limiting branch values at $p$ are nonpositive. Choose a branch satisfied by $q_i$, taking its index constant on a subsequence. Its limiting value at $p$ is zero by convergence of $q_i$ and the poses. Its gradient limits to some $n\in N(p)$. For large $i$ the branch value at $p$ is at least $-\kappa h_i$, because its gradient is a unit vector and it was satisfied at $q_i$. Increasing by $h_i d$ makes its value strictly positive, contradicting failure at $b_{h_i}$. This proves the claim. The argument includes singleton clauses.

Each shared branch is affine, so $[q,b_h]\subset E$. Taking $q=p$ also gives $[p,b_h]\subset E$. Both segments then lie in $C$. Fixing one sufficiently small $h$ gives the required relative neighborhood of $p$.

**Consequence.** If $C\setminus S$ is connected, then one polygonal equivalence class carries $|C|$, and $V(M)\ge |C|$. Indeed the local lemma makes each global polygonal class relatively open on $C\setminus S$. The complement of each class there is also relatively open, as the union of the other classes. Since $S$ is null, the semialgebraic approximation proof applies to all the volume.

Conversely, if $|C|>V(M)$, removal of $S$ separates parts of positive volume: at least two positive-volume semialgebraic classes are required by the preceding theorem, and on $C\setminus S$ each such class is relatively open with relatively open complement. In particular, every possible gap for a saturated relaxed optimizer needs a material separator of points which visit actual reentrant edges and whose effective normals in that **same material point** admit a nonnegative nonzero balance on at most four normals. Those normals may come from different poses. The argument does not assert that every such point is a cut point, or that every local force balance prevents passage.

For a global relaxed optimizer at $M=4$, an oversized material block can be used to avoid adding artificial block normals on $C$. Anchor a material point at zero and choose, for instance, a block containing the radius-seven ball in its interior. The saturated component containing the anchored body itself follows the entire relaxed pose continuum. By the relaxed diameter bound it is contained in the radius-six ball. Endpoint restrictions still apply.

## A finite cover of the actual reentrant contacts suffices

Suppose $C$ is compact and connected, and $T$ is contained in a finite union of compact connected **semialgebraic subsets of $C$**. Then any two points of $C$ can be joined inside $C$ by a finite concatenation of straight segments and paths in these subsets. In particular one equivalence class contains all of $C$ and ordinary passing bodies approximate its full volume. This applies when $T$ itself is semialgebraic, since it is compact and has finitely many compact connected semialgebraic components. It includes finite $T$. Contact with smooth outer walls may still run over an arbitrary infinite set.

To prove this claim, merge any overlapping subsets in the finite cover until the resulting islands $Z_1,\ldots,Z_k$ are disjoint. Each is compact connected semialgebraic. Distinct islands are a positive distance apart. Outside their union the set $C$ is locally convex by the first case in the local connection lemma.

First consider any two points in one rectifiable-path component of $C$. There is a length-minimizing rectifiable path joining them: take paths of bounded lengths tending to the infimum, parametrize with bounded speed on $[0,1]$, and use compactness, Arzelà–Ascoli and lower semicontinuity of length. A minimizing path, taken in arclength parametrization, is locally straight off the islands. In a convex neighborhood the segment joining two sufficiently close successive path points is allowed and has least possible Euclidean length; equality in this comparison forces the subpath to be that segment. An entire subarc avoiding the islands in its relative interior is thus a segment, including its endpoints by continuity.

Follow the minimizing path to its first island, if any. Connect its first and **last** hits there by a semialgebraic arc in that island (a point is allowed). Continue on the original path after the last hit. Any next island is separated by positive distance, so the interval up to its next hit contributes one straight segment. Repeat. No island already used can occur in the remaining suffix. Thus at most $k$ island arcs and $k+1$ straight segments suffice. This also shows that rectifiable and semialgebraic-path components coincide: compact semialgebraic sets that are connected admit rectifiable semialgebraic arcs between their points, e.g. by splitting such an arc into finitely many pieces on which each coordinate is monotone.

Each of these components is closed in $C$. Indeed, for $p_n\to p$ in the closure of a component, take the chains above from a fixed point of that component to $p_n$. On a subsequence the ordered list of distinct islands is the same. All marked island entry and exit points have limits in their respective compact islands. The joining segments converge to segments in the closed set $C$. Within the islands reconnect the limiting marks by semialgebraic arcs. The resulting finite chain reaches $p$, proving closedness.

A component meeting no island is open as well, since every point in it has a convex relative neighborhood. If there is such a component it must therefore be all of $C$. Otherwise each component contains at least one entire island, so there are finitely many closed components. Connectedness of $C$ again forces one component. This proof uses no uniform length bound on a candidate family of continuous rigid motions.

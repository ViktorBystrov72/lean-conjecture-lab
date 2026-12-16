# Inner components transfer to a longer corridor

Suppose $B$ is a compact connected body with an ordinary or relaxed passage in $K_L$. For $\delta>0$ write
$$
B_\delta=\{p\in B:\overline B(p,\delta)\subseteq B\}.
$$
For every $0\le h<2\delta$, each connected component of $B_\delta$ has an ordinary continuous passage in $K_{L+h}$. The result permits arbitrary simultaneous exterior protrusions during the original trace and uses the inner component at its original size.

## Whole-motion transfer

For every $h\ge0$, the wall clauses give
$$
K_L\cap(K_L+h e_y)\subseteq K_{L+h}. \tag{1}
$$
In fact, if a world point $Q$ and $Q-h e_y$ both belong to $K_L$, use $Q$ for the lower reentrant test, the lower $y$ bound and both outer $x,z$ bounds. Use $Q-h e_y$ for the upper reentrant test and upper $y$ bound. The upper alternatives become $Q_z\le1$ or $Q_y\ge L+1+h$, and the upper outer bound becomes $Q_y\le L+2+h$.

At every reference pose of $B$, the image $P$ of any material point of $B_\delta$ centers a closed radius-$\delta$ ball inside $K_L$. Set $e=\delta-h/2>0$. If
$$
|Q-(P+(h/2)e_y)|\le e,
$$
then both $|Q-P|\le\delta$ and $|Q-h e_y-P|\le\delta$. By (1), the whole radius-$e$ ball about $P+(h/2)e_y$ lies in $K_{L+h}$. This proves the same positive clearance for every point of $B_\delta$ at every reference pose after translating the trace by $(h/2)e_y$.

At the marked entrance, $Q$ itself lies in the old entrance whenever it is in the indicated ball, so the shifted inner body fits the entrance with the same clearance. At the marked exit, $Q-h e_y$ lies in the old exit. Translating that exit by $h e_y$ is exactly the new exit. For the strong exit one can append a straight upward translation if needed. For an ordinary original passage the shifted trace is already continuous. For a relaxed original passage the shifted trace is compact and connected and belongs to an open set of poses in which the chosen component still fits. The connected component of that open set containing the trace is path connected, since $SE(3)$ is locally path connected. Join the two marked poses there. This constructs an ordinary continuous passage for the component, including the full motion between its endpoints.

## A narrower corridor for the material ball centers

Let $L\ge4$, $0<\epsilon\le1/16$, $c=\epsilon/\sqrt2$ and $w=1-\epsilon-c$. Each connected component $C$ of $B_\epsilon$ in an ordinary passage has an ordinary passage through a corridor of square width $w$ and clear length $L+2c$. In unit-width coordinates, $C/w$ passes $K_{(L+2c)/w}$.

At any pose let $(x,y,z)$ be the world center of a material ball of radius $\epsilon$. Its four coordinate shifts by $\epsilon e_x$, $-\epsilon e_y$, $\epsilon e_y$ and $-\epsilon e_z$ give
$$
x\le1-\epsilon,\qquad \epsilon\le y\le L+2-\epsilon,\qquad z\ge\epsilon .
$$
The shifts $(-c,c,0)$ and $(0,-c,c)$ also lie in the ball. Their reentrant clauses give
$$
(x\ge c\ \lor\ y\le1-c),\qquad (z\le1-c\ \lor\ y\ge L+1+c).
$$
Subtract $(c,\epsilon,\epsilon)$ from the centers. The four outer walls become $x'\le w$, $0\le y'\le L+2c+2w$ and $z'\ge0$. The lower reentrant clause has threshold $w$ in $y'$ and the upper one has thresholds $w$ in $z'$ and $L+2c+w$ in $y'$. These are exactly the width-$w$ corridor inequalities. The marked entrance and exit still fit their respective arms, since each original transverse coordinate at an end is at least $\epsilon$ from the ends of its unit interval. Scaling the material and translations by $1/w$ then gives the stated continuous rigid path. [Wall inequalities in Lean](Translation.lean)

The width $w$ is the smallest width of an aligned translated square corridor containing the entire radius-$\epsilon$ erosion of $K_L$. To see this, any such corridor of width $w'<w$ must have a lower height translation $a_y\le\epsilon$ and an inner $x$ threshold $a_x\ge1-\epsilon-w'>c$, from the two outer walls. For sufficiently small $t>0$, the point $(c+t,1-c-t,1/2)$ lies in the erosion and violates the translated lower reentrant clause. Its distance from the original forbidden wedge is $\sqrt2(c+t)>\epsilon$, and its ball fits the other walls. Indeed its $x$ is below $a_x$, while its height exceeds $a_y+w'<1-c$ for small enough $t$.

For a relaxed passage use any $0<\epsilon'<\epsilon$ in the placement formula. Every center of $B_\epsilon$ then has the positive clearance $\epsilon-\epsilon'$ in the width-$w(\epsilon')$ corridor. The compact connected transformed pose set lies in a single path component of the open feasible set, so the corresponding normalized component has an ordinary passage. In either the ordinary or relaxed case, compress this normalized passage to $K_L$ by the [length comparison](ORIENTATIONS.md#which-supremum-can-be-larger), taking $\epsilon'\uparrow\epsilon$ in the relaxed case. For every largest inner component $C_\epsilon$ this proves
$$
|C_\epsilon|\le (1-(1+1/\sqrt2)\epsilon)^3 V^*(K_L).
$$
The same normalized passage gives $\operatorname{diam}C_\epsilon\le w\sqrt{33}$ by the [marked diameter bound](../upper/CHORD_YAW.md#a-diameter-bound-from-the-corner-contact).
In particular, if $B$ is an ordinary maximizer, the lower limit of $(|B|-|C_\epsilon|)/\epsilon$ as $\epsilon\downarrow0$ is at least $3(1+1/\sqrt2)|B|$. For a maximizer that is the closure of a connected open set with compact $C^2$ boundary, the inner parallel sets are connected at sufficiently small radii by the tubular normal retraction. Their first-order volume loss is the surface area. Thus its surface area is at least $3(1+1/\sqrt2)|B|$. If $B$ is a relaxed maximizer, the loss to $C_\epsilon$ is at least $W(L)-V^*(K_L)+(1-w^3)V^*(K_L)$. These estimates include any loss caused by components separating under erosion.

## Quantifying the loss at length four

Let $C_\delta$ be a largest-volume connected component of $B_\delta$, with volume zero if the core is empty. A largest volume exists since distinct components of positive volume have summable volumes. If all components have zero volume, any nonempty component suffices. Put
$$
D_\delta(B)=|B_\delta|-|C_\delta|.
$$
Then for $0\le h<2\delta$,
$$
|B|-V(L+h)\le |B\setminus B_\delta|+D_\delta(B). \tag{2}
$$
The first term is bounded by $588\pi(R+\delta)^2\delta$ for a saturated swept-intersection component in a material block of radius $R$. Indeed each point of $B\setminus B_\delta$ is within $\delta$ of the boundary, so the [uniform boundary-neighborhood estimate](../variational/CARVE.md#finitely-many-graph-directions) applies. One may choose such a saturated relaxed maximizer at each $L$ sufficiently close to four. Enlarge it to the component of the swept intersection containing it, retaining the endpoint restrictions. That component follows the same relaxed trace, so it has the same maximal volume. The uniform diameter bound allows the same block radius throughout after anchoring the material origin.

Take $L=4-h$ and $\delta=h>0$ in (2). If there is a relaxation gap $G=W(4)-V(4)>0$, then every such maximizing component at $4-h$ satisfies
$$
 D_h(B)\ \ge\ G-588\pi(R+h)^2h
$$
for all sufficiently small $h$. Here $W(4-h)\ge W(4)$ by length compression in the range where the uniform diameter bound is below the total length, and the [left-limit formula](RELAXATION.md). Conversely, finding saturated relaxed maximizers $B$ at $4-h$ with $D_h(B)=O(h)$ uniformly as $h\downarrow0$ would prove $W(4)=V(4)$ and a finite upper left slope of $W$ at four. Indeed (2) gives $W(4-h)-V(4)=O(h)$, and $W(4-h)\ge W(4)\ge V(4)$. The [stationarity theorem](STATIONARITY.md) would then give a positive volume multiplier at the benchmark. Even a sequence with $D_h(B)\to0$ suffices for equality of the two suprema, without a slope estimate.

There is also a fixed-body consequence. If a relaxed maximizer at $L\ge4$ has one interior component with full volume, then
$$
V(L)=W(L)=\lim_{h\downarrow0}V(L+h).
$$
Choose finitely many compact cubes in that interior component covering all but any prescribed volume tolerance. Connect a point of each cube to the others by finitely many polygonal paths in the same open component. The resulting compact connected material subset lies a positive distance from the complement of the interior, so it belongs to one component of $B_\delta$ for some $\delta>0$. Equation (2), or the passage of that component directly, yields the volume up to tolerance for every $0\le h<2\delta$. Length compression gives the matching comparison with $W(L)$. The argument allows positive-volume bodies with thin boundary pieces. It requires control of the material component carrying the volume, which is open for unrestricted maximizers of $K_4$.

The pointwise inclusion (1) is checked in [Translation.lean](Translation.lean), with the scalar height margins in [PoseLift.lean](PoseLift.lean). The geometric transfer and the connectedness argument above apply to the full pose trace.

## A saturated passing component with a positive erosion deficit

The connected-component term in (2) can stay bounded away from zero even for a saturated component of an actual continuous passage through $K_4$. Set $a=1/8$ and use material coordinates $(u,v,w)$. Start with
$$
B_0=\bigl([0,a]^2\cup[-a,0]^2\bigr)\times[-a,a].
$$
Its two boxes meet along a segment. The following ordinary passage contains two marked poses at the same lower reentrant edge. The first applies the identity rotation and translation $(0,1,1/2)$. The second applies the half-turn about $e_z$ and the same translation.

The first pose fits because $u<0$ implies $v\le0$ on $B_0$. The second fits by the symmetry of $B_0$ under $(u,v,w)\mapsto(-u,-v,w)$. Start with the identity rotation and center $(-1,1/2,1/2)$ in the entrance. Slide the center right to $(0,1/2,1/2)$ and then raise its $y$ coordinate to one to reach the first mark. During the first segment the body has $y,z\in[1/2-a,1/2+a]$ and $x\le a$. During the second, any point with $x<0$ has material $v\le0$ and hence world $y\le1$. All outer walls hold throughout both segments.

From the first mark retrace the $y$ translation to $(0,1/2,1/2)$ and slide the center right to $(1/2,1/2,1/2)$. At this center perform the entire half-turn. The material radius is at most $\sqrt3/8<1/4$, so the body stays strictly inside the lower corner cube at every intermediate rotation. With the half-turn orientation retrace the two translations to reach the second mark. The same wall checks apply to the half-turned material since it is the same set. Return the center to $(1/2,1/2,1/2)$ with that orientation, proceed along the middle to $(1/2,11/2,1/2)$, and then raise it to $(1/2,11/2,2)$ in the exit. The middle slide stays in $0\le x,z\le1$, $0\le y\le6$. The last slide stays in $0\le x\le1$, $5\le y\le6$, $z\ge0$ and ends at $z\ge1$ for all material points.

Now take the full swept intersection for this trace, with the endpoint constraints, in any bounded rectangular material block containing $B_0$. Let $B$ be its connected component containing $B_0$. The two marked poses apply the following clauses to every point of $B$:
$$
(u\ge0\ \lor\ v\le0),\qquad (u\le0\ \lor\ v\ge0).
$$
Thus every point is in one of the two closed same-sign quadrants times the $w$ axis. A point on either coordinate plane $u=0$ or $v=0$ has arbitrarily close points violating a marked clause. Hence the entire inner core $B_\delta$ is split between the two **open** same-sign quadrants, and every connected component lies on one side. For $0<\delta<a/2$, the core includes the inner boxes $[\delta,a-\delta]^2\times[-a+\delta,a-\delta]$ and $[-a+\delta,-\delta]^2\times[-a+\delta,a-\delta]$, since their radius-$\delta$ balls lie in the respective boxes of $B_0$. Therefore
$$
D_\delta(B)\ge(a-2\delta)^2(2a-2\delta)\longrightarrow1/256.
$$
This example has the uniform swept-intersection boundary estimate used above. A bound on the erosion deficit at volume maximizers must use more than saturation and that boundary estimate.

## A quantitative test for a connected inner core

Let $C$ be a compact connected component of a full swept intersection $E$ with the block and endpoint restrictions included. Use signed affine wall functions $L_{ij}$ with unit gradients. The index $i$ labels a whole clause and $j$ labels its one or two alternatives. Its condition is $\max_j L_{ij}\ge0$. In a two-branch clause the gradients are orthogonal. This holds at every corridor pose because the two reentrant walls meet at a right angle. Block and end placement restrictions have singleton clauses.

For $p\in C$ and $\tau>0$, collect the unit normals in the set
$$
N_\tau(p)=\{\nabla L_{ij}: \max_k L_{ik}(p)\le\tau,\ L_{ij}(p)\ge-\tau\}.
$$
Assume that for some $0<\kappa\le1$ and every $p\in C$ there is a unit direction $d_p$ with $n\cdot d_p\ge\kappa$ for all $n\in N_\tau(p)$. Then the whole inner core $C_\delta$ is nonempty and polygonally connected for every
$$
0<\delta\le \kappa^2\tau/256. \tag{3}
$$
In particular the erosion deficit vanishes at those scales. An empty normal set at a point imposes no condition there.

To prove the estimate, put $s=\tau/4$, $r=\kappa s/4$ and $b_p=p+s d_p$. For $q\in C$ with $|q-p|<r$, compare clause values along $[q,b_p]$. If a clause has maximum greater than $\tau$ at $p$, the corresponding branch stays above $\tau-s$ along this segment, since both endpoints are within distance $s$ of $p$. For any other clause, every branch nonnegative at $q$ has value greater than $-r$ at $p$. Its normal belongs to $N_\tau(p)$. At $b_p$ that branch has increased from its value at $q$ by at least $\kappa s-r\ge 3\kappa s/4$. The segment is in $E$ because each clause has at least one nonnegative branch at $q$. It belongs to $C$ because it is connected and meets $C$. The same argument from $q=p$ gives $b_p\in C_{\kappa s}$.

The distance to the forbidden open set of a clause is $(L_{i1})_+$ for a singleton and $\sqrt{(L_{i1})_+^2+(L_{i2})_+^2}$ for an orthogonal pair. This follows by independently moving along the unit normal directions until the respective coordinates reach zero. If $q\in C_\delta$, every such distance is at least $\delta$. For the near clauses along $[q,b_p]$, all branches nonnegative at $q$ are nondecreasing. Their same distance bound therefore persists along the segment. For the other clauses it follows from the branch above $\tau-s$. Thus if $\delta\le\tau-s$, the entire segment belongs to $C_\delta$. A ball contained in $E$ with center in $C$ lies in $C$, by its connectedness.

Take a finite cover of $C$ by its intersections with open balls of radius $r/4$ centered at points $p_i\in C$. Its overlap graph is connected. When two balls overlap in $C$, choose $q$ in their intersection and put $q'=(1-\gamma)q+\gamma b_{p_i}$ with $\gamma=\kappa/32=r/(8s)$. The point $q'$ remains within $r$ of both centers, since its displacement from $q$ is less than $\gamma(s+r)\le5r/32$. At $q'$ the near clauses at $p_i$ have a branch of margin at least $3\gamma\kappa s/4$. The other clauses have a branch of margin above $\tau-s$. In particular $q'\in C_{\kappa^2\tau/256}$. Apply the segment argument to $q'$ and either center to connect $b_{p_i}$ with $b_{p_j}$ inside the core at every scale in (3). Every point of $C_\delta$ also connects to the apex of one cover ball. These finite segment chains prove the claim.

By separation, the hypothesis holds at a point whenever the distance from zero to $\operatorname{conv}N_\tau(p)$ is at least $\kappa$, or the normal set is empty. In particular, if the active normals do not balance at any point of a fixed $C$, some uniform $\tau,\kappa>0$ exist. Otherwise take a convergent sequence of material points with $\tau\downarrow0$ and near-balanced normals. Carathéodory's theorem in $\mathbb R^3$ gives at most four normals at each point. Their labeled poses and convex weights admit limits by compactness, and the limit normals are active at the common material point. The limiting combination would be zero.

For the length comparison at four, suppose $G=W(4)-V(4)>0$. For all sufficiently small $h$, every saturated relaxed maximizer at $4-h$ has positive $D_h$ by (2). Applying the contrapositive of (3) with $\tau=\sqrt h$ and $\kappa=16h^{1/4}$ gives a material point and at most four near-active normals whose convex combination has norm less than $16h^{1/4}$. Each comes from a clause with maximum at most $\sqrt h$ and has branch value at least $-\sqrt h$ there. This is a quantitative constraint on the contacts of maximizing bodies approaching the benchmark. It accommodates unit-wall contacts as well as contacts at the reentrant edges.

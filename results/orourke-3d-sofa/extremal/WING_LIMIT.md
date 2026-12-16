# Exterior-wing estimates for a relaxed passage

Consider a compact connected body $B$ with a relaxed passage through $K_4$, of volume $v>53/20$. For any specified compact connected pose family $H$ witnessing it with actual end placements, some pose $g\in H$ satisfies
$$
 |gB\cap\{x<0\}|\ge v-U,\qquad |gB\cap\{z>1\}|\ge v-U,\qquad
 U=635712367/250000000.
$$
This extends the [ordinary-passage conclusion](../upper/TWO_ELBOWS.md#positive-mass-in-both-exterior-wings) to the compact limit that appears in the existence problem. In particular both portions have volume greater than $0.107150532$ if a relaxed candidate exceeds the stated threshold.

Choose $m_j\uparrow4$ with $m_j>2+\sqrt2$. The [strict embedding argument](RELAXATION.md#gaining-clearance-by-shortening-the-corridor) gives connected polycubes $B_j$ containing $s_j B$, where $s_j=(m_j+1)/5\to1$, which admit ordinary paths in $K_{m_j}$. The mesh size can be chosen arbitrarily small relative to $1-s_j$. These paths may be taken within a vanishing neighborhood of $H$ in $SE(3)$. To see this, all initial transformed poses $(R,s_j b+(a_j,a_j,a_j))$, $a_j=(1-s_j)/2$, are uniformly close to the original compact trace. Shift the marked entrance placement left by $2a_j$ through the entry tube and the lower corner to obtain strict clearance of the axial cutoff. At the other end the transformed exit coordinates already have strict clearance, including the weak axial cutoff. The extended connected set differs from the transformed one by $O(a_j)$. Take an open neighborhood of the extended set with radius tending to zero and small enough to preserve admissibility for the chosen polycube. Its open path component containing the connected set joins the marked endpoints. No convergence of path parametrizations is required.

The ordinary wing-mass proof applies at these nearby lengths with the same $U$. Its compulsory orientations, diameter-six estimate, measurable subset tails, and orthogonal slab labels apply for $m_j>2+\sqrt2$. The slab cover implication at such a length is identical: if the two slab mass superlevels cover the time interval then the two-elbow product estimate gives $|B_j|\le53/20$. The two exterior tests $x<0$ and $z>1$ are independent of the length. Only the height of the second wing changes. Eventually $|B_j|>53/20$; choose poses $g_j$ with both exterior masses at least $|B_j|-U$.

On a subsequence $g_j\to g\in H$. Also $B_j\to B$ in Hausdorff distance and $|B_j|\to|B|$. The volume convergence follows from the inner copies $s_jB$ and bounded shrinking neighborhoods of the compact $B$. Thus $g_jB_j\to gB$ in Hausdorff distance with volumes converging to $|gB|$. Their symmetric differences tend to zero in measure: the exterior excess does so by outer neighborhood continuity, and then the interior deficit does so by total volume convergence. Intersection with either fixed exterior half-space preserves this convergence in measure. This proves the two inequalities at $g$.

Likewise, the [long-chord midpoint hole](../upper/LONG_CHORD.md#the-empty-ball) holds for relaxed passage at $K_4$. For endpoints $p,q\in B$ with $D=|p-q|>3$, apply the ordinary argument to $s_jp,s_jq\in B_j$ in $K_{m_j}$. At the last possible first-crossing event the vertical separation is at least $m_j$ in place of 4, replacing the hole radius by
$$
 r_j=\tfrac12\min(m_j,\sqrt{(s_j^2D^2-1)/2})-1.
$$
For large $j$ it is positive and tends to the asserted $r(D)$. Any point of $B$ strictly inside the limiting ball would give a point of $s_jB\subset B_j$ inside the forbidden ball for large $j$. This is impossible. Therefore all the opposite pairs in the pose $g$ clear the same collective midpoint neighborhood as in the ordinary proof, including a missing volume greater than $1.226$ in space and greater than $0.3065$ in the entrance material tube after the transverse reflection argument. These volumes alone do not bound the remaining material by $53/20$.

## Small wings and connected inner material

For any witnessing ordinary or relaxed pose trace $H$ at length $M\ge4$, put
$$
m(H)=\sup_{g\in H}\min\{|gB\cap\{x<0\}|,\ |gB\cap\{z>1\}|\}.
$$
For $\delta>0$ let $B_\delta$ consist of the material points whose closed radius-$\delta$ ball lies in $B$. If
$$
m(H)<2\pi\delta^3/3 ,
$$
every connected component of $B_\delta$ has volume at most $V(M')$ for every $M'\ge M$. This estimate does not depend on a trial volume or an angular classification of the slab normals.

At any pose, select the wing of mass below $2\pi\delta^3/3$. If a point of $B_\delta$ entered that wing, its carried radius-$\delta$ ball would contribute at least a hemisphere to the same open half-space. The body already lies in the corridor, so every point of that hemisphere would count as wing material. The hemisphere has the stated volume. Thus the entire core is in the transverse unit slab opposite the selected wing at each pose. Every connected component is compact and follows the same ordinary or relaxed trace. The [same-length and extended slab-cover argument](SLAB_COVER.md) supplies ordinary passing bodies at $M'$ approaching its volume. Equivalently, in the [depth and height transfer](BRIDGE.md#a-clearance-test-using-depth-and-height-together) there is no opposite pair along the trace and $G(a)=+\infty$ for every $a>1$.

Write $C_\delta$ for a largest-volume connected component of the core, using volume zero if the core is empty. Such a largest component exists whenever any component has positive volume, by finiteness and additivity of volume. Under the preceding wing condition,
$$
|B|-V(M')\le |B\setminus B_\delta|+\bigl(|B_\delta|-|C_\delta|\bigr).
$$
For a saturated swept-intersection component, the first term is at most the [boundary-neighborhood bound](../variational/CARVE.md#finitely-many-graph-directions) $588\pi(R+\delta)^2\delta$. The second term measures precisely the volume of inner material outside the largest connected component.

In particular, suppose $m(H)=0$ and the interior of $B$ is connected and has full volume. Then $|B|\le V(M')$. Indeed choose finitely many compact cubes in the interior covering volume arbitrarily close to $|B|$. Join them by polygonal paths in the open connected interior. Their finite union and paths form a compact connected subset of the interior, so they lie in the same component of $B_\delta$ for some $\delta>0$. This conclusion also holds with a single full-volume interior component.

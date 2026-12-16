# Summable costs for a single sequence of walks

Use the [integer graph](REMOTE_GRID.md) without changing its tolerance,
grid size or adjacency. Write $N(W)$ for the number of vertices in a
walk, $T(W)$ for the number of edges changing label, and $L(W)$ for
the sum of maximum-entry distances between successive center rotations.

**Theorem.** Fix **any** relaxed maximizer $B$ at six in entrance
coordinates and use its outer covers $S_n$ by the material cubes. There
are accepted walks $W_n$ for these very selections at all positive
integer levels. With $I_0=\{1\}$ and $I_j=(2^{j-1},2^j]\cap\mathbb N$
for $j>0$, we have
$$
  |S_n|\ge A_n-72n^2,\qquad
  \sum_{j\ge0}\ \max_{n\in I_j}
  \left(\frac{N(W_n)}{n^3}+
        \frac{L(W_n)}{n^2}+
        \frac{T(W_n)}{n^{3/2}}\right) \le C .                    \tag{1}
$$
Here and below $C$ denotes absolute constants that may increase.
One can require every transfer to use the same cell on both sides.
Alternatively the walks may be simple. The conclusion on costs works
for any fixed body in the entry box with a connected marked rotation
trace in the two exact labels.

In particular the same witnesses have $L=o(n^2)$ and $T=o(n^{3/2})$.
For fixed $M\ge6$ the scaled unions and the contractions
$nB/(n+4)$ have actual continuous passages whose lengths in the
rotation and translation coordinates satisfy the same summability
as $L$ in (1). The shortfall in volume is $O(1/n)$. The bounds on
the sums are uniform in $B$. We do not assert a uniform rate of decay
of their tails over all $B$.

A [uniform bound on both costs](../../../research/orourke-3d-sofa/attainment/ROTATION_BUDGET.md)
would suffice for rectifiable attainment. The exact
[ordinary criterion](REMOTE_ATTAINMENT.md) asks for uniform bounds
on block counts at each fixed resolution, and in particular bounded
transfers. Equation (1) allows unbounded transfers. It gives a
growth restriction even when the limiting
[minimum on a branch](../../../research/orourke-3d-sofa/attainment/BRANCH_BUDGET.md)
is infinite.

## Two distances for interpolation

Write $A,D$ for the closed lower and upper rotation sets of $B$
at width one. Work on the four positive facets of $[-1,1]^4$,
identifying coincident boundary points and antipodes. The four
rotation images cover $SO(3)$. Each facet is a three-cube of side
two. We work separately on each copy, taking preimages of $A,D$
and $S=A\cap D$. Thus $S$ imposes just the two full slab conditions
in $x,z$. Identity and the chosen exit are in $A,D$ respectively.
At the exit the height span is also at most one.

Fix $j$, put $m=2^j$, and reserve $\epsilon=1/(2000m)$ in the tests
on $B$. In the [rounding bound](REMOTE_GRID.md#the-geometric-estimate-behind-both-directions)
there is room for this much since
$$
 \sqrt3+\sqrt{114}/40+1/2000 <2
$$
by $\sqrt3<1.7321,\sqrt{114}<10.678$. For every $n\in I_j$,
any point of a level-$n$ rotation cell passing a label on $B$
at width $1+\epsilon$ makes its center pass that label on $S_n$.
For each material site use any point of $B$ in its closed cube.
The same assertion holds for the extra height test.

Use two auxiliary cubical meshes of side
$$
              d=2^{-18}/m,\qquad a=2^{-8-\lceil j/2\rceil}.
$$
Neither mesh changes the integer graph.

* In a fine cube meeting a label, that label holds throughout at
  width $1+\epsilon$. The rotation error in a signed pair test is
  at most $2\sqrt{38}\sqrt3\,d\le\epsilon$, even with $2d$ in
  place of $d$. Each disjunction keeps a winning branch for each
  material triple.
* For $q,r$ in **touching coarse cubes on the same facet**, both
  in $S$, **both** labels hold at width $1+\epsilon$ along the
  whole segment between them. In fact for an ordered material
  difference $p$, take one component $G(q)$ of $H(q)p$ in the
  [homogeneous formula](REMOTE_GRID.md#definition-of-the-integers)
  and $J(q)=|q|^2$. Put $U=G-J$. At a switch $U\le0$ in either
  slab coordinate. For $q_t=(1-t)q+tr$, $0\le t\le1$,
  $$
      U(q_t)=(1-t)U(q)+tU(r)-t(1-t)U(q-r)
         \le 2J(q-r).
  $$
  Here $|G(v)|\le\sqrt{38}J(v)$ even at zero. As $J(q_t)\ge1$,
  the width loss is at most $2|q-r|^2\le24a^2\le\epsilon$.
  Taking all ordered pairs gives the two slab tests, which suffice
  for both labels. No interpolation of an arbitrary disjunction
  with different winning branches is being used.

## A boundary count on all scales

In one chart mark all closed grid cubes of side $h$ meeting a fixed
closed set $E$. Two grid sites are neighbors if they differ by at
most one in each index. Count a marked site as exposed if it touches
the chart boundary or has an unmarked neighbor. Let $b(h)$ be this
count. Then
$$
                   \sum_{k\ge0}2^{-3k}b(2^{-k})\le C .           \tag{2}
$$
The chart boundary costs $O(h^{-2})$ at each scale. For every
remaining exposed site choose an unmarked neighbor. At most 26
sites choose the same one. Its concentric half cube lies at
maximum-norm distance between $h/4$ and $2h$ from $E$ within the
chart. At any one point only a bounded number of dyadic sizes
can occur, and at each size these half cubes are disjoint. Integrate
their multiplicities over the chart. This also covers empty or
full markings.

Sum these counts over the fine grids for both labels and the four
facets to get $b_j$, and over the coarse grids for $S$ on the four
facets to get $c_j$. The sets are fixed across the scales. Each
coarse size occurs at most twice and $a$ is comparable to
$m^{-1/2}$. Consequently
$$
                  \sum_{j\ge0}\left(b_j/m^3+c_j/m^{3/2}\right)
                       \le C .                                  \tag{3}
$$

## A graph with components of the switch set represented separately

Make a vertex for every marked fine site, keeping the label and
the facet. Join same-label sites with touching closed cubes, also
allowing a common sign reversal across charts. For the coarse
marking of $S$, take **one extra vertex per connected component
of marked sites within each chart**. Call these the switch vertices.
The number $H_j$ of them is at most $c_j$. Every component has
an exposed site, for example a site of largest first index.
Join a switch vertex to each fine site of either label in this chart
whose cube contains some point of $S$ in its component's closed
union. Include no other edges.

Choose fine sites at the two marks with the required labels.
There is a walk between them. Indeed, on a connected marked rotation
trace use the finite closed cover by rotation images of fine cubes
intersected with their exact labels and the trace. An intersection
of equal labels gives a graph edge by the quaternion representation.
At an intersection of different labels, the common rotation lies
in $S$. Use the switch vertex on the first facet to change label
there, then a same-label edge across the seam if necessary. This
also works if several charts or cubes contain the common point.
The intersection graph of the nonempty sets in the cover is connected.

Take a shortest walk between the two chosen fine sites. It visits
each switch vertex at most once. To bound its length we next count
distance levels, rather than all marked sites.

## Collapsing the exposed levels

Give each vertex its graph distance $f$ from the start, using zero on
the other connected components. Adjacent values differ by at most
one. On the chosen walk $f$ is exactly the step index starting at
zero. In a **single** set $F$ collect the $f$-values of the exposed
fine sites over both labels and all charts. In particular $|F|\le b_j$.
Define $g(0)=0$ and
$$
           g(k+1)-g(k)=\mathbf1_{\{k\notin F\}}.
$$
At most $b_j$ increments have been deleted.

Fix one label and chart. Place its grid at $\{1,\ldots,l\}^3$,
$l=2/d$, and leave every exterior site of $\mathbb N^3$ unmarked.
On each directed neighbor edge $uv$ put the integer
$$
 e(u,v)=
 \begin{cases}
    g(f(v))-g(f(u))&\text{if both sites are marked},\\
    0&\text{otherwise}.
 \end{cases}
$$
Its absolute value is at most one. Around **every** triangle of
neighbors the sum is zero. This is automatic except possibly with
two marked sites and a missing one. Both marked sites are then
exposed and their distance levels are equal or consecutive, so their
compressed values coincide.

There is a potential $P$ on the whole lattice with
$e(u,v)=P(v)-P(u)$. One proof starts at the layer of last coordinate
zero, using induction on dimension, and integrates one layer at
a time along vertical edges. The two triangles of each elementary
vertical square propagate the horizontal differences to the next
layer. This works also over a diagonal edge of the preceding layer,
since all four corners remain neighbors. The triangles give all
diagonal differences between layers. The dimension-zero case is
one vertex. This proof includes holes of arbitrary topology.

Normalize $P$ at the origin to zero. It vanishes throughout the
exterior by connectedness there, and hence on the outermost sites
as well. We have $|P|\le3l$ on the chart by taking coordinate steps.
Across a seam both incident sites are exposed and in the outermost
layer, so their compressed difference and potential difference are
both zero. Thus one can use the potentials of the various charts
on a single walk. Put zero at switch vertices.

If $p$ is the number of edges of the shortest walk, sum the
increments of $g$ along it. They telescope as differences of $P$
except on at most $2H_j$ edges at switch vertices, where the
discrepancy is at most $6l+1$. It follows that
$$
          p\le b_j+6l+2(6l+1)H_j
               \le C\big(b_j+m(1+c_j)\big).                     \tag{4}
$$
In particular there is no factor for the number of times the walk
crosses chart seams.

## Realization at the requested mesh

On the fine part join centers through each common point, working up
to sign. Join the two marks to their prescribed centers. At a switch
vertex connect each incident fine center to a point of $S$ witnessing
its incidence. Join those two points by choosing a simple chain of
coarse sites in the component, taking one actual point of $S$ per
intermediate site and interpolating along the chart. If both ends
belong to one site, use the single segment between them. Both labels
are available throughout this interpolation at width $1+\epsilon$.
Use at most one transfer, and only if the incident labels differ.

All the fine pieces cost $O(1+p)$ segments of length $O(d)$.
Coarse pieces cost $O(a^{-3})$ segments of length $O(a)$ since the
components used are distinct. A facet segment of length $s$ gives
a walk of $O(1+ns)$ level-$n$ vertices. For example divide it into
pieces of length at most $1/n$. Each meets a bounded number of
level-$n$ cubes on this chart by their side $1/(40n)$, and their
closed intersection graph connects the two ends. Choose incident
cells at the junctions, changing labels in one common cell. At
a seam one may choose different charts on the two sides since the
cells touch. Retain the exact marks during rounding. These vertices
pass by the initial error estimate.

The resulting walks satisfy
$$
 \begin{aligned}
   T(W_n)&\le c_j,\\
   N(W_n)&\le C(1+p+a^{-3}+na^{-2})
              \le C(b_j+m(1+c_j)+m^2),\\
   L(W_n)&\le C N(W_n)/n .
 \end{aligned}
$$
The last bound follows by comparing the two centers to a common
rotation on every edge. Equations (3) and (4) give (1), since
$m<2n$. Loop erasure only deletes edges between repeated vertices
and preserves the cost bounds. The size condition follows from the
[series bounds](REMOTE_GRID.md): $|S_n|\ge n^3 V\ge A_n-72n^2$.

The [physical construction](REMOTE_GRID.md#from-a-finite-witness-to-a-whole-continuous-passage)
rotates inside each visited cell through its center using two straight
quaternion segments. The rotation length there is $O(1/n)$, and
support translations are Lipschitz in rotation with absolute constants
on the bounded material box. Each transfer costs at most $M+2$ and
the end slides cost $O(M+1)$. Thus the total length is at most
$C(1+N(W_n)/n+(M+2)(1+T(W_n)))$. Restricting to the contraction of
$B$ preserves the motion. Its volume is $(n/(n+4))^3V$, which proves
the stated volume estimate for both constructions.

## Verification

[RemoteTubeChord.lean](RemoteTubeChord.lean) checks the homogeneous
identity, the two slab inequalities along the chord, and the numerical
slack for rounding and the two meshes. [RemoteLevelCost.lean](RemoteLevelCost.lean)
checks the lattice integration in arbitrary product steps, the level
compression and the triangle identity with missing sites.
[RemoteLevelPath.lean](RemoteLevelPath.lean) checks the normalization
on the three-dimensional chart, the bound for the potential, and
telescoping along the shortest walk with exceptional edges. Use the
[upper verifier](verify_exposure.py). The chart construction, count
over scales and passage estimates are written arguments.

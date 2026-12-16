# When does a single continuous passage attain the series?

Fix $M\ge6$ and the [integer coefficients and witnesses](REMOTE_GRID.md).
Write $V$ for the value of the series. A witness consists of its connected
set of material sites and an accepted finite walk, with repetitions allowed.
The following criteria concern ordinary continuous or rectifiable passages.
They do not presuppose that a limiting connected set of poses is a path.

For any candidate at the full value, the [boundary theorem](REMOTE_SHELL.md#the-volume-carried-by-a-boundary)
also reduces the material to a connected set of volume zero. The
reconstructed volume is the objective and the entire pose test is
unchanged.

For the outer covers of a relaxed maximizer, [a simultaneous estimate](REMOTE_BUDGET.md)
controls the growth of both rotation length and transfer count.
The normalized costs are summable over dyadic scales. The bounds
in the criterion below are stronger.

## Counting blocks of a walk

Use the maximum entry distance for rotation matrices. For a walk $W$ let
$b_j(W)$ be the smallest number of consecutive nonempty blocks of its
**vertices** such that within each block

* the label is fixed, and
* every two center rotations have distance at most $2^{-j}$.

Take $j=1,2,\ldots$. Center rotations have rational entries, so this is a
finite test. Greedily extending each block until it first fails is optimal.
Truncating or deleting an initial portion of any partition of the list
cannot increase its block count.

**Criterion.** The following statements are equivalent.

1. Some compact connected body of volume $V$ has an ordinary passage.
2. At an unbounded increasing sequence of levels $n$ one can choose witnesses
   $(S_n,W_n)$ satisfying
   $$
   |S_n|\ge A_n-72 n^2,\qquad
   \text{for every }j,\quad \sup_n b_j(W_n)<\infty. \tag{1}
   $$
3. Such choices exist at every dyadic level, with the same quantifier order
   in (1).

In each version one may restrict $S_n$ to a component of a
[height word](REMOTE_HEIGHTS.md) and the walks to simple paths.
The required bounds can depend arbitrarily on $j$. It is essential to
use the **same** sequence of witnesses at all fixed resolutions. Separate
minimizations for each $j$ need not give such a sequence.

### From an ordinary maximizer to (1)

Put the body in the entry box and choose the finite labeled rotation arcs
of the [path criterion](REMOTE_NORMALIZATION.md#two-tests-on-rotations).
Use the outer cover by all material cubes meeting the body. The volume
bound of the series gives
$$
0\le A_n-|S_n|\le A_n-n^3V\le72n^2 .
$$

Parametrize each of these finitely many arcs on $[0,1]$. Divide its time
into $2^n$ equal pieces. On each piece use the cells whose rotation images
meet that piece, with the arc's label. They pass the graph test and their
intersection graph is connected by the closed-cover argument. Choose a
walk between cells containing the two endpoint rotations of the piece.
At a common endpoint the two lists join, even across different labels.
At the actual exit use a terminal cell containing its rotation.

Fix $j$. By uniform continuity there is a dyadic subdivision depth $d_j$
such that for **every** arc each depth-$d_j$ piece has rotation diameter at
most $2^{-j-1}$. For $n\ge d_j$ group the fine lists by these coarser time
pieces. The distance from any center to any represented rotation of its
cell is at most $\eta_n=\sqrt3/(40n)$ in the matrix metric, by applying
the quaternion estimate to the three coordinate vectors. Each group thus
has center diameter at most $2^{-j-1}+2\eta_n$. This is at most $2^{-j}$
eventually. The number of groups is bounded by the number of arcs times
$2^{d_j}$. The finitely many earlier walks give a finite additional bound
for this $j$.

Replacing a site set by its component in its height closure preserves the
walk and can only increase the count. Erasing a loop leaves a subsequence
of the vertices of the original walk, preserving the inequalities on
blocks. This proves necessity even with both restrictions. It also explains
why the proof needs no efficient estimate on $d_j$.

### Paths in a compact parameter space

Assume (1). Use the union $B_n$ of the selected closed cubes scaled by
$n/(n+4)$. The [finite witness construction](REMOTE_GRID.md#from-a-finite-witness-to-a-whole-continuous-passage)
gives a continuous path
$$
\gamma_n=(R_n,\theta_n):[0,1]\longrightarrow SO(3)\times[0,1].
$$
Here $\theta_n=0$ on lower vertices and $\theta_n=1$ on upper vertices.
At a change of label interpolate this parameter at the common rotation,
in either direction. Leave out the initial and final axial slides for now.
For a material point $p\in B_n$ and $(x,y,z)=Rp$ its placed coordinates are
$$
\left(1+x-\max x,\quad
 y-\min y+\theta(M+2-\max y+\min y),\quad z-\min z\right). \tag{2}
$$
All extrema are over the current rotated body. The two labeled placements
and the straight joining segments show that (2) belongs to $K_M$ throughout.
Initially $R_n=I$ and the $y,z$ widths fit. Finally the $x,y$ widths fit.

Use the maximum of the matrix and parameter distances. For fixed $j$,
a block of a partition at resolution $j+1$ lifts to a piece of diameter
at most $2^{-j-1}+2\eta_n$ including its entering and leaving rotations.
There are at most $b_{j+1}(W_n)-1$ changes of label. Each interpolating
segment needs at most $2^j$ pieces of diameter $2^{-j}$. For all sufficiently
large $n$ this gives a uniformly bounded number of path pieces of diameter
at most $2^{-j}$. The finitely many smaller $n$ have continuous paths and
admit their own finite partitions. Thus for every $j$ there is a finite
$K_j$ such that all paths admit partitions into at most $K_j$ closed time
intervals of image diameter at most $2^{-j}$. Degenerate pieces can be
discarded.

### Reparametrizing without a speed assumption

For each $n,j$ take one such partition. Let $\mu_{n,j}$ be a probability
measure giving equal mass to its intervals, uniformly within each interval.
Use the distribution function of
$$
\mu_n=\tfrac12\left(dt+\sum_{j=1}^\infty 2^{-j}\mu_{n,j}\right)
$$
as the new time. This function is a strictly increasing homeomorphism of
$[0,1]$ because the measure has no atoms and dominates $dt/2$. Every
interval in the $j$-th partition has new duration at least
$2^{-j-1}/K_j$. A time interval of strictly smaller duration contains no
whole partition interval, so it lies in at most two adjacent ones, up to
shared endpoints. Its image has diameter at most $2^{1-j}$. This proves
equicontinuity of the reparametrized paths for all $n$.

### Passing to the limit

The closed material box is compact. Pass to a Hausdorff-convergent
subsequence of $B_n$ with nonempty compact connected limit $B$, then to
a uniformly convergent subsequence of the paths by Arzelà–Ascoli. The
extrema in (2) are jointly continuous under these convergences. For
example the change in $\max x$ is bounded by the Hausdorff distance of
the rotated sets. Approximating each $p\in B$ by $p_n\in B_n$ and using
closedness of $K_M$ gives (2) for the limiting path, with the same endpoint
widths and endpoint parameters. The initial and final unit axial slides
produce a passage with the strong endpoint.

Finally,
$$
V\ge |B|\ge\limsup_n |B_n|
=\limsup_n\frac{|S_n|}{(n+4)^3}=V .
$$
The middle inequality follows by enclosing $B_n$ eventually in every
closed positive-radius neighborhood of $B$ and using continuity of
volume from above. The last equality follows from (1) and the series
bounds. This proves sufficiency.

## Rectifiable attainment

There is a quantitative variant. An attaining passage of finite length
in rotation and translation exists if and only if (1) can be satisfied
with
$$
\liminf_{j\to\infty} 2^{-j}\sup_n b_j(W_n)<\infty . \tag{3}
$$
For the forward direction use arclength parameters on the finitely many
labeled rotation arcs. For each $n$ subdivide them into pieces of length
at most $1/n$, using at most $nL+O(1)$ pieces for total rotation length
$L$. Choose **simple** walks in the lists of meeting cells. Each list has
bounded size uniformly in $n$, as proved below. For $n<2^j$, the resulting
total vertex count is $O(2^j)$. For $n\ge2^j$ instead group consecutive
pieces on each arc into blocks of length at most $2^{-j-1}$, first using
the vertex count if $n<4\cdot2^j$. When $n\ge4\cdot2^j$, greedily filling
a block to that length uses $O(2^j)$ blocks, since every piece has length
at most $2^{-j-2}$ and each nonfinal group has length at least $2^{-j-2}$.
The error $2\eta_n$ fits in the other half of the diameter budget.

Here is the uniform list bound. For unit quaternions $u,v$ the matrix
formula gives
$$
\|R(u)-R(v)\|_F^2=8(1-(u\cdot v)^2).
$$
After choosing a sign, $\|u-v\|_2^2=2(1-|u\cdot v|)$, at most one quarter
of the displayed squared matrix distance. The inverse radial map on the
unit sphere $u\mapsto u/\|u\|_\infty$ is Lipschitz since
$\|u\|_\infty\ge1/2$. Thus the centers of all cells meeting a piece of
diameter $1/n$, after choosing signs and dividing by $80n$, lie within
$O(1/n)$ of one point. On each of eight facets a cube of that size contains
only a bounded number of grid centers of spacing $2/(80n)$.

Conversely use the same uniformly convergent subsequence as above.
For any fixed $j$ the total contribution of the blocks to the variation
along a fixed partition into $m$ time intervals is at most
$$
(\sup_n b_j(W_n)+m)(2^{-j}+2\eta_n).
$$
Indeed one can insert all block junctions and sum bounds on the resulting
subintervals. The phase interpolations contribute at most
$\sup_n b_1(W_n)-1$, since every label change separates blocks even at
the coarsest scale. First pass to the path limit for that partition,
then let $j$ tend to infinity along (3). The bound is independent of $m$
and the partition, hence the limit path has finite variation. For fixed
$B$, the extrema in (2) are Lipschitz functions of $R$ on the bounded box.
Formula (2) and the two slides therefore have finite length as well.

Equivalently, one can require near-maximal witnesses with **$O(n)$
vertices and $O(1)$ changes of label**. Necessity follows from the list
bound and the fixed finite set of labeled arcs. For sufficiency, each of
the two linear quaternion segments for a vertex has rotation length at
most $\eta_n$ by the quaternion estimate on the whole segment. The phase
moves each have length one. Thus the lifted paths have uniformly bounded
length. Parametrizing by arclength on $[0,1]$ gives a uniform Lipschitz
bound, and the same compactness argument applies.

## A test using physical time

The [time-table criterion](REMOTE_TIMED.md) applies without labels,
including at shorter gaps. At six it asks for one sequence of integer
slopes $D_j$ such that all dyadic resolutions $n$ admit a table of
score at least $A_n/(n+4)^3$. The translations can be bounded by 21
in each coordinate. A constant slope suffices exactly for rectifiable
attainment, allowing any integer constant. The passage criterion for
general schedules and the series for a fixed schedule have Lean proofs.

A second reduction uses the [exact class of poses](REMOTE_VOLUME_SETS.md#fixed-traces-and-exact-pose-classes).
The problem is equivalent to exhibiting a zero-volume passing body
whose class contains a compact connected body of volume $V$. Deciding
whether every relaxed passage can be upgraded to an ordinary passage
also reduces to checking zero-volume bodies. That universal question
is stronger than the existence question for one maximizer.

## Status

The [single limiting shape](REMOTE_LIMIT.md) has volume $V$ and a
[relaxed passage](REMOTE_LIMIT.md) at full scale. All strict
contractions have ordinary passages. In the exact space of rotations
and phases, the remaining issue is replacing a connected subset by a
path for at least one maximizing shape. The [Lean proof](REMOTE_LEAN.md#the-limit-and-the-relaxed-maximum)
checks both formulations.
The [height closure](REMOTE_HEIGHTS.md) and the outer-neighborhood bound
in the [series proof](REMOTE_GRID.md#refinement-the-series-and-equality)
give necessary geometric conditions on a maximizer. The
[rotation contact criterion](REMOTE_CONTACTS.md) gives a different
approach on one limiting body. Failure of ordinary attainment forces a
continuum of balanced rotations in one label or a transfer with shrinking
components and specific contacts on four faces. None of these arguments
settles ordinary attainment.

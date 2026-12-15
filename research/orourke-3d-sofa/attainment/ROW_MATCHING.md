# Exact matching of two families of full rows

The radial variable of one row differs from that of the other by
a product of tilts. Solving this equation pointwise need not give
a continuous function of either row. The following connected-set
version suffices to construct some exact switch continua.

## A continuation lemma

Let $X,Y$ be nonempty compact connected metric spaces. Suppose
$f:X\times Y\to\mathbb R$ is continuous and
$$
             f(x,y_0)\le0,\qquad f(x,y_1)>0\qquad(x\in X).
$$
Some connected component of $f^{-1}(0)$ projects onto all of $X$.

First suppose the initial inequalities are strict. Put $Z=f^{-1}(0)$.
If no component projects onto $X$, each component misses a compact
fiber $Z\cap(\{x\}\times Y)$ and therefore has a clopen neighborhood
in $Z$ missing this fiber by
[compact separation](../../../results/orourke-3d-sofa/upper/REMOTE_CONTACTS.md#compact-labels-and-a-finite-joining-lemma).
By compactness and refinement this gives a finite clopen partition
$Z_1,\ldots,Z_m$ of $Z$ with every projection proper. Take pairwise
disjoint open neighborhoods $V_j$ in the product, one for each
$Z_j$, each missing a whole fiber $\{x_j\}\times Y$. For a small
$\delta>0$ the compact set $\{|f|\le 2\delta\}$ lies in their
union, and the endpoint values have absolute value above $2\delta$.
The sets cut out by the $V_j$ on this compact strip are disjoint
compact sets.

Use a sufficiently fine finite chain from $y_0$ to $y_1$ in $Y$,
which exists by connectedness. Uniformly for all $x$, successive
samples of $f$ differ by less than $\delta$, and two successive
samples in the strip are in the same $V_j$, by positive separation.
At each $x$ count modulo two the changes between negative and
nonnegative values in this finite list, assigning a change to the
common $V_j$ of its endpoints. There is an odd number of changes
in total.

Every individual parity is locally constant in $x$. Indeed signs
at nonzero samples remain fixed near $x$. Each maximal consecutive
block of zero samples is interior to the list, and together with
the two adjacent samples lies strictly inside the strip, in one
$V_j$. This persists nearby. On this block with its neighbors the
parity depends only on the two fixed signs at the neighbors. Edges
between nonzero samples that change sign also stay in their original
open set. This proves local constancy. By connectedness each parity
is constant, but the parity assigned to $V_j$ is zero at $x_j$.
This contradicts the odd total.

In the weak initial case apply the strict result to $f-\epsilon$
for positive $\epsilon$ tending to zero. A subsequential Hausdorff
limit of the resulting compact components is a continuum in $Z$
still projecting onto all of $X$. The component containing it works.

## The orthogonality equation

Use the [two row charts](TILTED_ROWS.md#statement-and-coordinates).
A full row means its width on the body is at most one, without
requiring a particular second row. Use the sign $\sigma$ of the
one-sided case and let $\nu_j=-1$ for $j=1$, $+1$ for $j=2$.
Write $\theta=\sigma\nu_j$. With signed slopes $u=\sigma s_i$,
$t=\sigma s_j$ and tilts $w=k_i$, $x=k_j$, the exact compatibility
condition is
$$
                         t-u-\theta w x=0.                      \tag{1}
$$
Indeed $s_2=s_1+k_1k_2$. An incident pair determines a unique
nearby rotation by normalization and the cross product, depending
continuously on the pair. When both rows are full this is a switch
without any further gate test.

Let $Y$ be a compact connected family of full rows $j$ containing
the origin and some row of $t=t_0>0$, with $|x|\le C t$.
For every sufficiently small compact connected family $X$ of
full rows $i$ with $u\ge0$, a continuum of exact switches realizes
**every row of $X$**, using only companion rows from $Y$. Indeed
the left side of (1) is nonpositive at the origin of $Y$ and
positive at its specified other point, uniformly when $u,|w|$
are small. Apply the continuation lemma. At any solution with
$C|w|<1/2$ we have
$$
              u/(1+C|w|)\le t\le u/(1-C|w|).
$$
These estimates localize the whole resulting continuum. When
$X$ contains the origin every such continuum contains the original
switch $p$, since $u=0$ requires $t=x=0$. In this case the
continuum belongs to the whole marked component $S_0$.

In particular one can use for $Y$ the projection of the
[separated continuum](OPPOSITE_SECTOR.md) onto its full row.
No choice of a single-valued section, monotonicity of either
projection or differentiability of a trace is involved.

## When the common chord in row i is low

Under the hypotheses of [the opposite sector theorem](OPPOSITE_SECTOR.md)
suppose the matching projection in row $i$ has height less than
one. Then **all** switches formed using a sufficiently small such
$Y$ belong to the component of $p$ in $P$, provided their other
row is in the local chart sufficiently near zero.

To see this, choose an interior $e$ of $D_i$. For each $(t,x)\in Y$
put $w=e t$ and use (1) to set $u=t-\theta w x$. Row $j$ remains
full. The strict improvement of the opposite sector theorem gives
a transverse margin $\gamma t$ in the partial row $i$ on all pairs
whose inner point has $Y_i\ge 1-\delta$ for some fixed $\delta>0$.
As in [the exact change of a partial row](SWITCH_RECENTER.md#a-strict-partial-direction-would-give-a-new-trace),
one first takes a neighborhood of the compact tight pairs and
uses the original slack on its complement. Lower points have
uniform height slack. These new rotations form a continuum in
$P$ containing $p$.

At a switch with the same row $j$, $|w|\le C' t$ by the high
pairs. Interpolate $w$ linearly to $e t$ at fixed $t,x$. The
margin at weight $\lambda$ is at least
$\lambda\gamma t-O(\lambda(1-\lambda)t^2)$ on the relevant pairs,
by the original full test and bounded second derivatives. The
strict low alternative handles the remaining pairs. Hence the
switch joins this continuum in $P$. The case $t=0$ is immediate.

Consequently in this low-chord case a component of $F$ meeting
$S'\setminus P$ arbitrarily close to $p$ cannot be joined to any
of these matched switches in $F$. More precisely all sufficiently
near points of $S'\setminus P$ are excluded from every such
component, by [the bounded-chain conclusion](SWITCH_SELECTION.md#bounded-chains-cannot-occur-arbitrarily-close).
This assertion uses connected pieces only. Existence of the
matching switches gives no automatic connection to them inside
$F$ at fixed full row $i$.

# Which normals must remain in a rescaled trace?

Use the [isolated slab hypotheses](MOVING_SLABS.md#the-local-assumptions)
at a pair of singleton faces with all fixed tests strict. Use the
scaling and convergence to finite $C,D$ in
[the line calculation](SLAB_LINE.md#statement), **without** its
requirement on the location of limits of used slopes.
Let $W$ be the set of all finite limits of subsequences of the
used slopes $q_j\in W_j$. This closed set lies in
$$
            \Omega=\{q:C(q)+D(q)\le |q|^2/2\}.
$$
The projected area law $\mu=M_C=M_D$ is supported on $W$, by
[the convergence of marked areas](SLAB_LINE.md#the-projected-areas).
It has no atoms by the same rim argument. Neither calculation
uses the line requirement.

**Theorem.** Let $G$ be a bounded open set of slopes. Suppose a
nonempty compact connected set $K\subset\Omega$ contains
$W\cap\partial G$. Then
$$
                  G\cap\operatorname{supp}\mu\ \subset K.        \tag{1}
$$
In particular a bounded part attached through a single point
cannot carry area off that point. Also a point of the area support
cannot lie inside a Jordan curve in $\Omega$. The latter conclusion
does not require a curve of used normals.

## Reconnecting the trace

For numbers $\eta_j\downarrow0$ chosen sufficiently slowly,
the closed $\eta_j$-neighborhood $K_j$ of $K$ contains
$W_j\cap\partial G$ for all large $j$. Otherwise compactness of
the boundary gives a limit in $W\cap\partial G$ outside $K$ or
a fixed positive distance from it. Equivalently the maximum
distance to $K$ on that boundary set tends to zero, using zero
for an empty set. The sets $K_j$ are compact connected.
On $K_j$ impose the two bounds in scaled material coordinates
$$
            C_j-(C_j+D_j-w_j)_+,\qquad D_j .
$$
The amount subtracted is uniformly $o(1)$ there by convergence
on compact sets. At used points of the boundary the constants
are unchanged. Discard the old moving tests indexed in $G$,
retaining those outside, including on $\partial G$.

Above each original rotation projecting to $\overline G$ in this
chart, take all the slopes of $K_j$ with its old sign and angle
in the local trivialization. Outside the preimage of $G$ keep
the original rotation as well. The graph over the source trace
is compact, as the two prescriptions are on closed sets. Its fibers
are connected even on the boundary, where the identity value is
among the replacements. A disconnection would project to disjoint
compact sets covering the connected source. These are the same
sign and label conventions as in the
[disk replacement](MOVING_SLABS.md#the-disk-replacement).
Only unmarked angles with strict planar margin have changed.
All new planes converge in physical coordinates to the original
planes at the two singleton contacts. If no rotation projects to
$\overline G$, (1) already holds at that index in the sense that
there is no area in $G$ there. For the contradiction below this
case is absent for all sufficiently large indices.

## Volume comparison

The only loss is to the first bound. It lies in a fixed box of
scaled coordinates. Indeed an offending point paired with a slope
$q\in K_j$ has $Z+q\cdot\xi$ between $C_j(q)-o(1)$ and $C_j(q)$.
Use the true support at the four unit coordinate offsets of $q$
to bound both coordinates of $\xi$ uniformly, then bound $Z$.
On any such fiber the total loss in $Z$ is at most the uniform
$o(1)$, since the old top obeys every true support. This costs
$o(h_j^4)$ in volume.

If (1) fails then $\mu(G\setminus K)>0$. On the first side take
the positive-area set of $\xi$ in the interior of the domain of
$C^*$ with uniquely minimizing slope
$$
             q_0\in G\setminus K
       \quad\text{for}\quad C(q)-q\cdot\xi .
$$
These coordinates account for the full indicated mass by
conjugacy, the null boundary of the domain and almost everywhere
differentiability in its interior. For each, restricting the
minimum to $(\mathbb R^2\setminus G)\cup K$ increases it strictly.
Indeed the objective is coercive and the restricted set is closed
and excludes the unique minimizer.

The old scaled roof converges on every such fiber to the
unrestricted minimum. Every fixed scaled height strictly below
the restricted minimum passes the new tests for all large $j$.
For positive-facing planes this follows by local uniform
convergence, coercivity uniform for late $j$, and the fact that
every bounded limit of remaining or inserted slopes is in the
restricted set. For the other planes use the
[neighboring graph estimate](SLAB_LINE.md#a-finite-variation-in-the-line-limit)
and the strict fixed tests. In particular a point below both
minima is material and survives, and vertical additions attach
to it. The [component argument](MOVING_SLABS.md#local-changes-preserve-the-material-component)
keeps the survivors and additions together. Fatou's lemma on
bounded boxes, increasing the boxes if necessary, gives strictly
positive lower limit for the gain divided by $h_j^4$. This
contradicts maximality in view of the loss estimate, proving (1).

## A ray with no continuation

Suppose $W$ lies on the line $x=0$. If it is bounded on one side
along the line then $\mu=0$. For instance if $W$ is bounded
below, enclose any specified point of $W$ in a rectangle with
bottom below all of $W$ and vertical sides off the line. Its
boundary meets $W$ in at most the single point on the top edge.
Take that singleton for $K$, or any singleton of $W$ outside the
open rectangle if there is no boundary point. In the latter case
one can always take a singleton of $W$ different from the specified
point, since a singleton support carries no area. Formula (1)
excludes the specified point from the area support. The other
orientation gives the same conclusion.

## Filling allowed neighborhoods

Call the local family saturated if every connected set of allowed
slopes inside a fixed chart neighborhood that meets the family is
in the family. It suffices to require this for closed disks. The
[interval products on the marked component](COMPONENT_TRACE.md#the-local-product)
give this property for the union of the used directions, including
after the angles are moved to make the gates strict. This property
is an extra hypothesis for a general chosen trace.

**Corollary.** For a saturated family, if $W$ lies in any line
then $\mu=0$.

Indeed if $W$ is empty this follows from the area law. At every
point of $W$ equality $C+D=|q|^2/2$ holds. Otherwise a small
closed disk about that point has strict width margin in the
limit, and is allowed and meets $W_j$ along a subsequence.
Saturation puts the entire disk in $W$, impossible. By the
[interval classification](SLAB_LINE.md#classification-for-a-nonzero-common-area),
if $\mu$ is nonzero then, after a rotation and translation of
slope coordinates, its support on the line is a nondegenerate
closed interval. In this coordinate change subtract affine
functions from the supports whose sum removes the constant
and linear terms of the translated quadratic. If the interval
is the whole line the [drift instability](SLAB_LINE.md#an-instability-for-any-speed-of-the-midpoints)
already excludes it. At any finite end the sum of the two
restrictions to the line is affine on the exterior ray, tangent
to the quadratic at the end. Thus the sum is strictly below the
quadratic on that ray, so $W$ has no points there. The preceding
rectangle argument finishes the proof.

The conclusion concerns all used slopes at the chosen scale.
A tangent line to just one component or to the measure alone
does not ensure that hypothesis.

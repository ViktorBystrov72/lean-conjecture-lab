# Locating a label obstruction on a maximizing trace

One may take the **whole connected component** of the two-label
union for the initial trace. This avoids a possible mismatch
between a topological obstruction in the ambient set of rotations
and an estimate on a trace that uses the corresponding directions.
For an isolated slab it is also possible to free the planar
gate on the affected trace by changing just the angle about the
slab normal.

## Restriction to one component

Let $A,D$ be the [closed rotation labels](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md)
of a relaxed maximizer. Let $P,Q$ be entrance and exit marks on a
connected rotation trace. Write $C$ for the connected component
of $A\cup D$ containing this trace. Then $C$ is itself a compact
connected marked trace, with labels $A_C=A\cap C,D_C=D\cap C$.
The closed cover gives a connected set of physical poses by the
usual intervals over switches, including the two marked slides.

Both restricted labels are unions of entire components of their
respective labels. Indeed any component meeting $C$ has connected
union with $C$. This applies also to any continuum of feasible
rotations for one label which meets $C$. In particular a path
starting in $C$ stays there. The obstruction in
[the two alternatives](LOCAL_GEOMETRY.md) can therefore be sought
using just $A_C,D_C$.

For clarity, the first alternative needs only a point at which
the following property fails for one restricted label $T$.

> For every neighborhood of the point there is a smaller
> neighborhood in which any two points of $T$ can be joined
> by a path of the same label in the first neighborhood.

If this holds at every point of $T$, each path component is
relatively open, and by compactness there are only finitely many.
The connected components are the path components. In particular
if $T$ is irregular in the sense of the two alternatives, such a
point of failure exists. The converse for irregularity is not
needed. If the two restricted labels are regular but there is
no chain between $P$ and $Q$, the limiting switch and both its
approaching families can be chosen on $C$. Their components in
the full labels still shrink to zero.

## Angular simplicity

Use the lower label. For the upper one reverse the axes as in
[the contact calculation](EDGE_BALANCE.md). Project a rotation to
its unoriented material slab normal $[R^T e_z]$. In a small disk
of directions choose a sign continuously. For each of the two
signs the rotations are a product of the disk with a circle.
Use an angle $\theta$ on that circle given by left rotation around
the world $z$ axis. Let $\Omega$ be the closed set of directions
where the width of the body is at most one.

For a direction $q$ in the disk and either choice of the sign,
write
$$
     G(q,\theta)=\max_{b\in B}\min\{\max_B x-x_b,\ y_b-\min_B y\}
$$
using that frame. It is locally Lipschitz, by uniform bounds on
the frame derivatives and compactness of $B$. On $\Omega$ the
condition for $A$ is $G\le1$.

At a point with $G=1$ use true outer extremizers in all active
branches, as in [the variation argument](PRESSURE.md).
Call the angle simple if **all** the angular derivatives of those
branches are strictly positive or **all** strictly negative.
Include both when a gate is tied. In the given angular coordinate
the derivatives for the $x$ branch at $r,b$ and the $y$ branch
at $b,s$ are $y_b-y_r$ and $x_b-x_s$, respectively. We impose
no condition at $G<1$.

At a simple angle with derivatives negative, $G$ is uniformly
strictly decreasing in $\theta$ on a product neighborhood.
Indeed take $\theta_1<\theta_2$ at the same nearby $q$. Use a
maximizing $b$ at the second angle. For this $b$ choose a branch
minimizing the two extremal values at the first angle. Take its
outer witness at the second angle. The value at the first angle
with this witness is at most $G(q,\theta_1)$, and at the second
angle it is at least $G(q,\theta_2)$. As both angles and $q$
approach the base frame, each limit of the selected indices is
active there, by the two extremal choices and continuity. The
derivative along the whole short arc is therefore at most
$-\eta$ with a uniform $\eta>0$. This proves
$$
         G(q,\theta_2)\le G(q,\theta_1)-\eta(\theta_2-\theta_1).
$$
Use the reversed angular coordinate for positive derivatives.
The boundary $G=1$ is consequently a single Lipschitz graph
in this neighborhood. Existence on the smaller disk follows by
strict inequalities at the two ends of a fixed short interval,
and the slope bound follows from the Lipschitz bound in $q$
and the strict decrease.

## The local product

Fix a direction $q_0$ represented in $A_C$. Suppose every lower
rotation in $C$ above $q_0$ for either sign is unmarked, is
outside $D$ and has a simple angle if $G=1$. The following
claims hold after shrinking the direction disk.

For each sign, the angles of $A_C$ at $q_0$ form finitely many
components, each a nondegenerate closed interval or the whole
circle. Each such component continues as a product over a
relatively closed subset $W_i$ of $\Omega$ in the disk. More
precisely a component interval has two Lipschitz endpoint
functions $\alpha_i(q)<\beta_i(q)$, with length bounded away
from zero, and the associated part of $A_C$ is
$$
         \{(q,\theta):q\in W_i,\quad
                          \alpha_i(q)\le\theta\le\beta_i(q)\}.
                                                               \tag{1}
$$
For a whole circle use the full angle fiber and $G<1$.
Different products have disjoint neighborhoods relative to
the preimage of a smaller disk. There are no other parts of
$A_C$ there.

To see this, at $q_0$ every angle component of $G\le1$ that
meets $C$ lies in $C$ by connectedness. At a strict angle there
is a whole strict interval and at an equality there is just
one local half-interval by simplicity. Thus every selected
component is relatively open in the compact selected fiber,
giving finiteness. In a proper interval the interior is strict
and the two endpoints extend by the preceding argument. A
fixed compact inner interval stays strict, and short adjacent
exterior intervals stay excluded except for the motion of the
endpoints. This proves the asserted continuation for the full
gate condition. For each $q\in\Omega$ of that disk the continued
interval either is contained in $C$ or misses $C$ by connectedness.
Test membership at its continuously chosen midpoint to see that
$W_i$ is relatively closed. For a circle use any fixed angle in
the trivialization. Compactness of $A_C$ excludes extra parts
away from the finitely many neighborhoods. It also excludes
switches and marks on this smaller patch.

Each $W_i$ contains every connected subset of the local
$\Omega$ which meets $W_i$. Lift that subset by the midpoint
section in (1) and use the component property of $C$.
In addition, every component of $W_i$ intersected with a
smaller closed disk meets the disk boundary. More explicitly,
take a point of $W_i$ over the open disk and consider the
component of its lift in the part of (1) over the closed disk.
This part is compact and its points over the open disk are
interior relative to $C$, since the other label is absent.
The component meets the rim by boundary bumping in $C$, which
has marks outside this part. Indeed a component missing the
rim would have a relatively clopen neighborhood missing the
rim by compact Hausdorff separation of components. It would
be clopen in $C$. Projecting the component gives the assertion
for the corresponding base point.

## From failure of local paths to a continuum of directions

Suppose the path property above fails at a lower rotation over
$q_0$ under these hypotheses. Then in every sufficiently small
direction disk there are compact connected sets $F_j\subset W_i$
in some closed subdisk and a nondegenerate Hausdorff limit $F$
with an open patch inside that subdisk. After discarding terms,
the $F_j$ lie in distinct local components of $\Omega$ in the
closed subdisk, different from the one containing $F$.

Indeed, if the base $W_i$ of the affected product were locally
connected throughout some disk about $q_0$, it would be locally
path connected there. This uses the locally compact metrizable
form of the Peano theorem. Equivalently take a relatively compact
connected open neighborhood and join its points by successively
refining chains of connected open sets of vanishing diameter,
with closures in the preceding open sets. The uniform limit on
the dense subdivision points gives a path by completeness in
a compact neighborhood. The angle intervals are homeomorphic
to a fixed interval by linear rescaling, so the product would
give the required local paths, a contradiction.

Take a point of failure of local connectedness of $W_i$ in
the disk, choosing a sufficiently small closed subdisk around
it. The component of that point in the restriction is not a
neighborhood there, using a subdisk inside an open set witnessing
failure. Thus distinct components approach the point. Each
reaches the rim by the preceding argument. Take a Hausdorff
limit, necessarily nondegenerate, and discard the component
of the limit from the sequence. A connected subset of $\Omega$
in this closed subdisk meeting $W_i$ lies entirely in $W_i$.
Hence the separation also holds in $\Omega$. This gives the
type of separation used in
[the crosscut argument](SLAB_CROSSCUTS.md#from-components-to-crosscuts)
whenever the limit has the specified graph patch.

## A trace with strict gates on this patch

One can now arrange assumption 1 of the
[moving slab argument](MOVING_SLABS.md#the-local-assumptions)
while preserving **all** the lower directions in the patch.
On each interval product interpolate its angle to the midpoint
by a continuous function of $q$ equal to one on an inner disk
and zero near the edge of the product chart. The circle products
need no change. This gives a continuous map of $C$ into $A\cup D$
equal to the identity on the other parts. It preserves both
marks. The new connected trace has the same set of unoriented
lower normals and only strict gates over the inner disk.
In particular the above $F_j,F$ can be taken among the actually
used directions. The fixed tests for variational arguments
are those of this new trace.

This reduction does not give the inward directions or the
surface strictness required in some slab comparisons. A
nonsimple angle, an endpoint or a switch elsewhere above the
same direction also prevents direct use of the reduction.

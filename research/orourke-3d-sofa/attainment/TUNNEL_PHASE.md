# Transfer between the two turns

## The two labels and the tube

For a rotated body write $x_p,y_p,z_p$ for the coordinates of a
material point $p$. At width $w$ the
[lower label](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md#two-tests-on-rotations)
requires $\operatorname{span} z\le w$ and, for every $p$,
$$
     \max x-x_p\le w\quad\text{or}\quad y_p-\min y\le w .
$$
The upper label requires $\operatorname{span} x\le w$ and, for every
$p$,
$$
     z_p-\min z\le w\quad\text{or}\quad \max y-y_p\le w .
$$
Thus both labels hold exactly when both transverse spans are at most
$w$. Necessity follows from the two unconditional slabs. For
sufficiency each slab supplies the first alternative of the other
label. With $w=1$ this identifies the intersection with the set of
rotations fitting a unit square tube. The [phase argument](TWO_TURNS.md)
describes its use on a continuous passage.

## Switch cells

For a fixed selection in the [finite graph](../../../results/orourke-3d-sofa/upper/REMOTE_GRID.md)
the same statement concerns the rotated **centers of the selected
material cubes** at the cell center, with tolerance $1+2/n$ in
physical units. It does not certify an exact unit tube for the cubes.

Run two graph searches. Let $P$ be the lower cells reachable from a
start by lower vertices, and $Q$ the upper cells reachable from a
terminal vertex by upper vertices. A walk with exactly one label
change exists if and only if **some cell in $P$ touches some cell in
$Q$**. Necessity follows by examining the changing edge. Conversely,
use the two single-label paths, reverse the upper one and join them
by that edge. The graph is undirected. The two cells can differ.

The sufficient special case $P\cap Q\ne\varnothing$ uses a change of
label at the same cell. A cell touches itself and here passes both
tests. [TunnelPhase.lean](TunnelPhase.lean) checks the two slab
equivalences, necessity of at least one change for any walk with
opposite endpoint labels and the same-cell construction. See the
[level-two computation](TWO_TURNS.md#the-one-transfer-test-on-the-maximizing-witness)
for an example. The general edge test is a written observation.

## A remark on the limiting body

For a finite union of compact polyhedra the **full feasible pose set**
is semialgebraic by quantifier elimination over the reals. Each of its
connected components is path connected. Thus a connected trace joining
the marks gives a path in the ambient component. The path need not lie
in the original trace. The same argument works for any compact
semialgebraic body. No conclusion about the regularity of an unknown
maximizer follows from this observation.

## The budget of the grid walk

The relevant quantities are the number of label changes and the
maximum-entry variation of the center list, as explained in
[the rotation bound](ROTATION_BUDGET.md). The finite measurements and
their scope are described in [the branch argument](BRANCH_BUDGET.md).

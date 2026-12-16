# A length bound for the rotation lists

For an accepted walk $W$ in [the finite graph](../../../results/orourke-3d-sofa/upper/REMOTE_GRID.md),
let $T(W)$ count adjacent vertices with different labels. Let $L(W)$
be the sum of the maximum-entry distances between consecutive center
rotation matrices. This distance is the metric used in the
[block criterion](../../../results/orourke-3d-sofa/upper/REMOTE_ATTAINMENT.md).
It differs from the rotation angle in radians.

## A sufficient condition

For every nonempty walk and $j\ge1$,
$$
        T(W)+1\le b_j(W)\le T(W)+1+2^j L(W).
$$
The $T(W)+1$ maximal constant-label runs must be separated. Within
each run start a block at its first vertex. Start a new block at the
first vertex for which the sum of successive distances from the current
block start exceeds $2^{-j}$. Triangle inequalities bound the diameter
of each block. Each new start within a run uses more than $2^{-j}$ of
length on edges disjoint from those used at earlier starts. Summing
gives the upper estimate, including runs with one vertex.

Consequently, witnesses with at least $A_n-72n^2$ sites at an unbounded
sequence of levels and uniform bounds on **both** $T$ and $L$ suffice
for ordinary attainment. In fact they suffice for
[rectifiable attainment](../../../results/orourke-3d-sofa/upper/REMOTE_ATTAINMENT.md#rectifiable-attainment).
Ordinary attainment alone does not require a length bound in the
criterion. The transfers alone control only the left inequality.

There is an [unconditional estimate](../../../results/orourke-3d-sofa/upper/REMOTE_BUDGET.md)
for a single sequence with the size condition. For any relaxed
maximizer we can achieve $\sum_k 2^{-2k}L(W_{2^k})<\infty$ and
$\sum_k 2^{-3k/2}T(W_{2^k})<\infty$ simultaneously. The denominator
powers still permit unbounded costs.

## The double-screw motion

The [certified motion](../../../results/orourke-3d-sofa/variational/DOUBLE_SCREW.md)
has 7304 segments. The two full slab phases meet at knot 3600. Its
total rotation angle is less than $4.502$ radians. For consecutive
quaternions $a,b$ put $d=a\cdot b$ and $G=|a|^2|b|^2-d^2$.
Each $d$ is positive. The normalized affine interpolation describes
the short arc, of rotation angle $2\arctan(\sqrt G/d)\le2\sqrt G/d$.
In units of $10^{-12}$ the sum of integer upper bounds
$$
     1+\left\lfloor\sqrt{\left\lfloor4\cdot10^{24}G/d^2
                             \right\rfloor}\right\rfloor
$$
is 4501305600148. Run `python3 rotation_budget.py` to check this
arithmetic. Its other angle and distance reports are floating-point
estimates. The transfer location comes from the slab certificate.

This finite length yields grid walks for the outer covers of this
particular body with one transfer and uniformly bounded center-list
length. Use the subdivision into pieces of length at most $1/n$ and
the uniform bound on the number of cells meeting one piece in the
[rectifiable case](../../../results/orourke-3d-sofa/upper/REMOTE_ATTAINMENT.md#rectifiable-attainment).
The number of visited cells is $O(n)$ and each step costs $O(1/n)$.
One can choose the same switch cell for the end of the first phase
and the start of the second. This argument does not identify the
length of a sampled list with the angle of the original motion.

## The size condition fails

For the specific polyhedral union counted in the double-screw note,
$$
 V_{\rm ds}=82249929726018575/42717469848109056
             <1.925441<1.929463<V
$$
by [lengthening Bolt's passage](BOLT_EXTENSION.md). If $s_n$ counts
the cubes meeting this body in the fixed entry box then
$s_n/n^3\to V_{\rm ds}$. Indeed the cover is inside the closed
$\sqrt3/n$ neighborhood, and the body is compact. Since $A_n/n^3\to V$,
eventually $A_n-s_n>72n^2$. Dividing 72 by the volume difference
alone gives no finite cutoff for this conclusion. The argument concerns
this particular union. A larger body following the same poses would
require a separate volume argument.

[RotationBudget.lean](RotationBudget.lean) checks metric, counting and
rational inequalities. The geometric passage, the conversion to grid
walks and the limit comparison above are written arguments.

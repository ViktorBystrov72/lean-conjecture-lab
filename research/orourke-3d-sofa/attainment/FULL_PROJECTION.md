# A common projection at the selected switch

Use the whole marked component of the two closed rotation labels.
Suppose each label has only finitely many components of diameter
at least any given positive number. Give the rotations two colors,
constant on each connected component of either label. Let a switch
$p$ of unit transverse widths be approached in this component by
switches of the opposite color. In particular one can take the
switch of [the selection theorem](SWITCH_SELECTION.md) and color
by reachability using finitely many connected pieces.

Use row $i$ of [the two charts](TILTED_ROWS.md), with coordinates
$X_i,Y_i,Z_i$ at $p$, and denote by $F$ the label in which this
row is full. Assume that $p$ is the only nearby point of $F$ in
the component with its $i$-th row exactly unchanged. A
[free low point](FREE_SECTOR.md) for that row suffices. Indeed
the unchanged unit width would activate the same full wall there
at another rotation. Put
$$
 E_j=\{(Y_i,Z_i)(b): b\in B,\ X_i(b)=j\},\qquad j=0,1.
$$
For a sign $\sigma$ write
$$
 I=\{c\in\mathbb R:
 c(t_1-t_0)\ge \sigma(z_1-z_0)
 \text{ for all }(t_j,z_j)\in E_j\}.
$$
Assume $I$ is nonempty and bounded.

**Claim.** The two convex hulls of $E_0,E_1$ intersect. For each
$c\in I$ the maximum of $\sigma z-ct$ on $E_1$ equals the minimum
on $E_0$. The common points lie on this same level line. In
particular the following alternatives exhaust the possibilities.

1. There is a point in $E_0\cap E_1$. If $I$ has two distinct
   elements, the common projection is unique even in the convex
   hulls.
2. The interval consists of one number $c$. A point of one
   $E_j$ is strictly between two points of the other on the level
   line for $c$. The three points can be taken from the material.

Thus one can test for a common unit chord of the hull. If the
two ends cannot both be taken from the material, it suffices to
look for a collinear triple on parallel faces after projection.
There is no assumption about which heights are above the gate
threshold.

## Proof

Boundedness in both directions forces both strict signs of
$t_1-t_0$. By the last assertion of the
[completion argument](TRANSFER_LIFT.md#applying-the-completion),
if the unit vector along the row were absent from the convex hull
of the full outer-minus-inner differences, switches with exactly
that row and the opposite color would approach $p$. To spell out
the use of that assertion, the completion is defined on the full
labels, before restriction to the marked component. Use the
chosen colors on that component and one fixed color elsewhere.
Each component of either full label meeting the marked component
lies in it. If the finiteness assumption holds only on the marked
component, the proof still works. The switches whose components
must shrink in the compact separation argument already belong to
the marked component, as do all components meeting them. In the
last boundary step it is enough to exclude images lying in the
selected shrinking component. Those images are switches in the
marked component. A switch with unchanged row in that component
must be $p$ locally, so it cannot be one of them.

Consequently the unit vector is in that convex hull. Taking the
two barycenters of the projected ends gives an intersection.
Conversely any common projection of two convex combinations
gives the unit vector by using product weights on all pairs.
For $c\in I$ the ordering of the two linear forms persists on
the convex hulls. Equality at the common point forces every
positively weighted end in either combination to attain equality.
Two distinct values of $c$ therefore determine a single point
for **all** these ends. For one value, the level faces are
closed intervals on the same line, possibly points. Every
endpoint of either interval comes from the respective $E_j$ by
compactness. If the intervals meet and the two original sets are
disjoint, an endpoint of one lies strictly inside the other.
This proves the claim.

## Test in the other row

In the coordinates $(X,y,U)$ of the other row, with $y=Y-1$,
the roles of the transverse coordinates are exchanged, possibly
with reflections. The axial coordinate changes by reflection
and translation. Hence there is one $(x,t)$ with
$(x,t,0),(x,t,1)\in\operatorname{conv}B$. In checking this with
an inequality
$$
                 a X+b y+d(U-w)\le k
$$
valid on the entire body, impose
$$
              a x+b t\le k-\max(-dw,d(1-w)).
$$
Use the same $x,t$ for all such inequalities. A gate disjunction
cannot be imposed on a hull point without an additional argument.
If $I$ contains two different numbers, the two points are
material and one may impose all the gate disjunctions as well.

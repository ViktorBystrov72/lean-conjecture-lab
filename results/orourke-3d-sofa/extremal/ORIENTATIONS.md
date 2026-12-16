# A four-point test for an orientation

Throughout, the clear length is $M>0$ and $B$ is a nonempty compact material set. The notation $K_M$, Entry and Exit follows the [source survey](../SOURCES.md). For a fixed rotation $R$, write $P=RB$, with coordinates $p=(x_p,y_p,z_p)$, and write $x_+,x_-,y_+,y_-,z_+,z_-$ for the six coordinate extrema of $P$.

**Theorem.** The oriented body has a translate in $K_M$ if and only if every subset of at most four of its points has such a translate, at this same orientation. Four is sharp for $K_4$, even when $B$ is connected and has positive volume. For semialgebraic $B$, an entire passage is equivalent to connectivity between explicit entrance and exit sets in a closed semialgebraic subset of $SO(3)$.

## Removing the translations

The outer walls give $x\le1$, $0\le y\le M+2$, $z\ge0$. The two other wall conditions are
$$
(x\ge0\ \lor\ y\le1),\qquad (z\le1\ \lor\ y\ge M+1).
$$
If $(R,b)$ is feasible, increase $b_x$ to $1-x_+$ and decrease $b_z$ to $-z_-$. These changes preserve all the inequalities, with the same $b_y$. The two translation choices depend continuously on $R$. Linear interpolation to them gives a deformation retraction of the whole feasible pose space, with $b_y$ fixed.

With these choices let
$$
 A=\{p\in P:x_p<x_+-1\},\qquad C=\{q\in P:z_q>z_-+1\}.
$$
The residual translation $t=b_y$ must meet exactly the following constraints:
$$
 -y_-\le t\le M+2-y_+,\qquad
 t\le 1-y_p\ (p\in A),\qquad
 M+1-y_q\le t\ (q\in C).
$$
The result is a closed interval, possibly empty. Its endpoints are the supremum of the lower bounds and the infimum of the upper bounds. The global lower and upper bounds are always present. Comparing every lower bound with every upper bound gives the following equivalent orientation test.

1. $y_+-y_-\le M+2$.
2. For every $p\in A$, $y_p-y_-\le1$.
3. For every $q\in C$, $y_+-y_q\le1$.
4. For every $p\in A$ and $q\in C$, $y_q-y_p\ge M$.

The strict tests defining $A,C$ treat points on a reentrant face correctly. Supremum and infimum suffice even when these sets omit their extreme points. The closed set of rotations passing the four tests is denoted by $\Omega_M(B)$. Indeed its graph with the residual translation is a closed subset of $SO(3)$ times a bounded closed interval, as follows directly from closedness of $K_M$ and continuity of the two selected translations. Projection from this compact set preserves closedness.

A failure of (1) uses two points attaining the heights. A failure of (2) uses $p$, a point attaining $x_+$ and a point attaining $y_-$. The reflected failure of (3) also uses at most three points. A failure of (4) uses $p,q$, a point attaining $x_+$, and one attaining $z_-$. In each case the same inequalities still fail for that subset alone. Feasibility of a translate passes to every subset in the forward direction. This proves the stated finite test.

## Sharpness for a solid

Use $M=4$. Take the union of the $y$-axis segment from $y=0$ to $y=3$, the segment $-3/4\le x\le3/4$ at $y=z=0$, and the segment $-3/4\le z\le3/4$ at $x=0,y=3$. Let $B$ be its closed $1/16$-neighborhood in the maximum norm. This is a connected union of three rational boxes.

In the identity orientation, the two tips $p=(-3/4,0,0)$, $q=(0,3,3/4)$ belong respectively to $A,C$ while $y_q-y_p=3<4$, so the whole solid fails. For a subset of the solid to have $x$ span greater than one, it must contain two points in the bottom crossbar box, since the distance in $x$ between a point from outside that box and any other point is at most $3/4+2/16<1$. Similarly a $z$ span greater than one needs two points in the top crossbar box. These boxes are disjoint in $y$. Consequently any triple has at most one of the two spans greater than one. Every member of its $A$ lies in the bottom box, at height at most $1/16$ above zero, and every member of its $C$ lies in the top box, at height at least $3-1/16$. The other tests follow since the full height range is $[-1/16,3+1/16]$. All triples fit at the identity orientation with a suitable translation.

## Connecting orientations

The normalized start is any pose with the entire body at $0\le y,z\le1$. An axial translation to the left puts it inside Entry and gives an approach inside $K_M$. The normalized finish has $0\le x\le1$ and $M+1\le y\le M+2$. There, an axial translation upward gives a strong finish. Since $x,z$ have been normalized, the entrance orientations are exactly those of width at most one in both $y,z$; the exit orientations require widths at most one in both $x,y$. Each such orientation has at least one normalized placement at its stated end. For an original passage, normalizing its two translations preserves these endpoint transverse requirements.

Let $\Gamma$ be the compact graph of normalized feasible $(R,t)$. Over a compact connected set $H\subset\Omega_M(B)$, the inverse image in $\Gamma$ is connected. Otherwise, a separation into two nonempty closed sets would project to a closed cover of $H$. The two projected sets must be disjoint, since any fiber meeting both would separate its closed interval of allowed translations. This contradicts connectedness of $H$.

If $B$ is semialgebraic, both $\Gamma$ and $\Omega_M(B)$ are semialgebraic by quantifier elimination. Every connected component of a semialgebraic set is semialgebraically path connected. Thus to test traversal it suffices to test whether a connected component of $\Omega_M(B)$ meets both endpoint orientation sets. The entire inverse image of such a component is a connected semialgebraic set, so a continuous semialgebraic curve joins any selected normalized endpoint placements. The axial segments complete the passage. This statement covers polyhedra and finite point sets, including disconnected ones. For general compact $B$ the argument up to connectedness of the graph still holds; an arbitrary connected compact pose set need not contain an arc.

For a concrete convex body in $K_4$, even the full feasible pose space fails to be locally path connected. Its feasible rotations include an arc whose lift forces oscillation between the two turns. A local lift behaves differently when strict opposite protrusions make the residual translation unique. [Example and height estimate](POSE_LIFT.md)

For a semialgebraic body of diameter below six and $M\ge4$, test (1) always holds. Tests (2) and (3), as well as the two endpoint orientation sets, are independent of $M$. At a rotation satisfying them let $g(R)=\inf_{p\in A,q\in C}(y_q-y_p)$, taking $+\infty$ when one set is empty. The last test is $g(R)\ge M$. Thus the only length-dependent obstruction in rotation space for such a body is a pair of opposite protrusions, witnessed by the four material points above. If no such pair occurs then increasing $M$ keeps the individual orientation feasible for every larger length. Passage still requires a connected route of orientations.

## Which supremum can be larger?

**Compression lemma.** Let $0<m\le M$. Suppose that at every instant of a passage in $K_M$, the total $y$ span is at most $m+2$. Use the same rotations and translate each pose downward by $b=\max(0,h-m-2)$, where $h$ is its largest $y$ coordinate. This is a passage of the same body in $K_m$.

Indeed all new heights are in $[0,m+2]$, by the assumed span when $b>0$. Every point with $x<0$ keeps height at most one. Every point with $z>1$ began at height at least $M+1$, hence within one of the top height $h\le M+2$. After the translation its height is at least $m+1$, either because $b=0$ or because the new top height is $m+2$. The other walls are unchanged. The top height is continuous by compactness, so the translation is continuous. At an actual entrance $b=0$. At an actual exit the body has height span at most one and its old minimum height is at least $M+1$, so the whole body ends inside the new exit. The strong $z$ requirement is preserved.

In particular the previously proved [uniform diameter bound](../upper/SEPARATION.md) gives
$$
\mathcal B(K_M)\subseteq\mathcal B(K_m)\quad(4\le m\le M),\qquad
V^*(K_4)\ \ge\ V^*(K_6)=V^*(K_M)\quad(M\ge6).
$$
Here $\mathcal B$ denotes the class of traversable compact connected bodies up to rigid motion. The first inclusion uses $\operatorname{diam}(B)<6\le m+2$ to check the lemma. The reverse comparison between $K_4$ and the stabilized class remains open.

The full four-point translation equivalence for any indexed set with attained $x$ maximum and $z$ minimum, the outward-wall normalization, and the pointwise wall check for compressing a passage are formalized in [Translation.lean](Translation.lean). They can be checked from the repository root with `lake env lean results/orourke-3d-sofa/extremal/Translation.lean`. The four-point theorem is named `four_point_translation`. The optimality of four and the connectivity arguments above are written proofs.

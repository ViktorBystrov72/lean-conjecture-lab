# Directions of approach at a failure of ordinary passage

Consider the [two rotation tests](../../../results/orourke-3d-sofa/upper/REMOTE_NORMALIZATION.md)
on one compact connected body $B$ of diameter less than $M$, with $M\ge6$.
Write $A$ and $D$ for the lower and upper closed subsets of $SO(3)$,
$K=A\cap D$, and $S\subset A\cup D$ for the compact connected rotation
image of a relaxed passage. Mark the entrance $P\in S\cap A$ and exit
$Q\in S\cap D$. A chain means a finite chain of paths, each lying in
one of $A,D$. A chain from $P$ to $Q$ gives an ordinary passage.
The path may leave $S$.

The [contact argument](../../../results/orourke-3d-sofa/upper/REMOTE_CONTACTS.md)
finds a continuum of balances or a limiting transfer if no chain exists.
The two cases below give further restrictions. In the first case only
certain contact tests can enforce a first-order equality. In the second
one needs contact information on **both** ends of each inner face,
as well as a common direction of approach through the two full slabs.

## A lemma on accumulating connected sets

Let $T$ be closed in an open subset of Euclidean space. Let $C\subset T$
be a nondegenerate continuum, meaning a compact connected set of more
than one point. Suppose that every point of $C$ is in the closure of
$T\setminus C$. For $p\in C$ write
$$
 D_T(p)=\left\{\lim_j\frac{q_j-p}{|q_j-p|}:q_j\in T\setminus\{p\},
                \ q_j\longrightarrow p\right\}.
$$
Define $D_C$ in the same way. On a dense countable intersection of
relatively open sets in $C$ both statements hold.

1. Every direction obtained by shrinking secants from $p_j\in C$ to
   $q_j\in T$ with both endpoints tending to $p$ belongs to $D_T(p)$.
   This also holds with $C$ in place of $T$. In particular
   $D_C(p)=-D_C(p)$.
2. Every linear functional has a zero in $D_T(p)$. In particular these
   directions span at least a plane.

**Proof of 1.** Take a countable basis of open caps on the unit sphere.
For each cap $U$ and positive integer $k$, the set of $p\in C$ for
which there is no $q\in T$ at distance strictly between zero and $1/k$
from $p$ with direction in $U$ is relatively closed. Indeed, a witness
of failure stays a witness for nearby base points. Exclude the relative
boundaries of all these closed sets, also for $T=C$.
At a remaining point a limiting secant direction outside $D_T(p)$
would belong to a basis cap with closure disjoint from $D_T(p)$.
By compactness of the sphere this cap is absent at $p$ for some $k$.
Its absence is then uniform near $p$, a contradiction. Swapping the
ends of secants in $C$ proves the symmetry.

**Proof of 2.** For a linear functional $f$ with rational coefficients and
positive integers $k,l$ consider the relatively closed set of $p\in C$
where
$$
 |f(q)-f(p)|\ge |q-p|/k\qquad (q\in T,\ |q-p|<1/l). \tag{1}
$$
It has empty relative interior. Otherwise take a nondegenerate
subcontinuum $F$ in that interior of diameter less than $1/l$.
Such a set exists in every relatively open patch of $C$. Center a small
closed ball there with some point of $C$ outside, and take the component
of its center in the intersection. This component meets the sphere by
boundary bumping. To see this, a component missing the sphere has a
relatively clopen neighborhood in the intersection missing the sphere,
by compact Hausdorff separation. That neighborhood is then clopen in $C$.

Now $f$ embeds $F$ homeomorphically onto a nontrivial closed interval.
Take $p$ above an interior value and $q_j\in T\setminus C$ tending to $p$.
For large $j$, $f(q_j)=f(p_j)$ for some $p_j\in F$ tending to $p$.
Applying (1) at $p_j$ forces $p_j=q_j$, impossible.
Exclude the countably many sets (1). If some real linear functional
never vanished on the compact set $D_T(p)$, the same would hold with
a uniform positive lower bound on the absolute value for a rational
one nearby. Compactness of the sphere would imply (1) at $p$ for some
$k,l$. Baire's theorem gives the stated dense set. Both assertions are
invariant under invertible differentiable changes of chart with
differentiable inverse, normalizing nonzero tangent vectors after applying
the derivative. This proves the lemma.

### Why the lemma applies to a label

Call a compact label regular here if each of its connected components
is path connected and for each $\varepsilon>0$ only finitely many
components have diameter at least $\varepsilon$. If a label $T$ fails
this property there is a nondegenerate continuum $C\subset T$ in a
rotation chart, consisting entirely of balanced points of $T$, to which
the lemma applies.

Indeed, distinct components of diameter bounded below have a nondegenerate
connected Hausdorff limit after extraction. It lies in a single component
of $T$, which we can discard from the approximating sequence.
Every point of the limit is approached from other components.
At an unbalanced point all nearby feasible rotations can be joined in
any prescribed neighborhood, by the
[local angular flow](../../../results/orourke-3d-sofa/upper/REMOTE_CONTACTS.md#local-paths-at-an-unbalanced-rotation).
Thus the entire limit is balanced. Restrict to a nondegenerate
subcontinuum in a chart.

If some component $H$ fails to be path connected it fails to be locally
connected, by the Hahn–Mazurkiewicz theorem. There are $x\in H$ and
an open neighborhood in $H$ in which the component of $x$ fails to be
a neighborhood of $x$. In a sufficiently small closed chart ball about
$x$ inside that neighborhood, the component of $x$ in the intersection
still fails to be a neighborhood. There are points approaching $x$
in pairwise distinct components of this intersection. Each of these
meets the sphere by boundary bumping. Take a Hausdorff limit. It contains
$x$, meets the sphere, and lies in the component of $x$ in the intersection.
Inside the ball all its points are balanced by the confined local flow.
Take the component containing $x$ in the part of the limit in the
concentric half-sized closed ball. This gives the required $C$, again
using boundary bumping. The other components approach each point of $C$
from outside $C$.

## First alternative, one label

Use world coordinates at $R\in C$. A branch $e_i\cdot d\le1$ with $d$
a rotated ordered difference has angular gradient $g=d\times e_i$.
The tests are
$$
\begin{array}{lll}
 A:& z_r-z_p\le1,& x_r-x_p\le1\ \lor\ y_p-y_s\le1,\\
 D:& x_r-x_p\le1,& z_p-z_s\le1\ \lor\ y_r-y_p\le1 .
\end{array}
$$
Material indices are independent. Let $G$ consist of the gradients of
tight singleton tests and of tight branches with the other branch
**strictly above one**. Its closure is allowed. For each tie where both
values equal one retain the pair $(g,h)$ separately. At every point of
the dense set from the lemma, in angular coordinates,
$$
\begin{array}{rl}
 g\cdot v\le 0 & (g\in G,\ v\in D_T(R)),\\
 g\cdot u=0 & (g\in G,\ u\in D_C(R)),\\
 (g\cdot u)(h\cdot u)\le0 & ((g,h)\text{ a tie},\ u\in D_C(R)).
\end{array} \tag{2}
$$
For the first line keep the material indices fixed and differentiate
along a sequence defining $v$. A strict companion cannot become feasible
along its tail. For a tie the same operation gives
$\min(g\cdot v,h\cdot v)\le0$. Apply this and the first line at $u,-u$
to obtain the last two lines.

Consider any balance using **only** $G$, with all retained weights
positive. Every summand is nonpositive on $D_T(R)$ and the weighted
sum vanishes. All summands therefore annihilate the span of $D_T(R)$.
In three dimensions this gives
$$
 \boxed{\ \dim\operatorname{span}\{\text{gradients carrying positive
 weight in any of these balances}\}\le1.\ } \tag{3}
$$
The bound holds for the union of the supports of all such balances at
$R$. In particular, if no gate is tied there, a balance exists and
either a gradient is zero or two nonzero gradients point in opposite
directions. In the former case the corresponding difference is exactly
$e_i$. In the latter case, if the rows agree, a convex combination
of the two differences equals $e_i$. If the rows differ, the two
differences are in the coordinate plane of the rows since both torques
are parallel to the third axis. These are statements about actual
differences or their convex averages, as indicated.

The non-strict test at a tie cannot simply be replaced by two
inequalities. Formula (3) makes no such replacement. In particular
a balanced continuum supported by ties is still a possibility.

## Second alternative, transfers between regular labels

Assume both labels are regular, yet no chain joins $P,Q$.
Color a point red when a chain from $P$ reaches it and blue otherwise.
Some switch $R_*\in S\cap K$ is approached by switches in $S\cap K$
of the opposite color. Otherwise the colors are both relatively closed
on the switch set and the
[finite joining lemma](../../../results/orourke-3d-sofa/upper/REMOTE_CONTACTS.md#compact-labels-and-a-finite-joining-lemma)
applies.

Let $R_j\to R_*$ be such switches of the opposite color. The components
of $R_j$ in both labels have diameters tending to zero. Otherwise one
fixed component contains infinitely many of the $R_j$ and, by closedness,
also $R_*$. Each component has just one color.

**Both types of protrusion are necessary.** Every neighborhood of $R_*$
meets both $S\cap(A\setminus D)$ and $S\cap(D\setminus A)$.
If, for example, $S$ locally lies in $A$, intersect $S$ with a small
closed ball there, centered at $R_*$ with some point of $S$ outside.
The component containing $R_j$ in this intersection reaches the sphere.
For large $j$ it therefore has diameter at least half the radius and is
contained in one component of $A$, a contradiction. The argument for
$D$ is identical.

At $R_*$ write $y_-,y_+$ for the two extreme heights. Put
$$
\begin{aligned}
 X&=\{r-p:x_r-x_p=1\},&
 X_*&=\{r-p:x_r-x_p=1,\ y_p\ge y_-+1\},\\
 Z&=\{p-s:z_p-z_s=1\},&
 Z_*&=\{p-s:z_p-z_s=1,\ y_p\le y_+-1\}.
\end{aligned}
$$
The [restricted balances](../../../results/orourke-3d-sofa/upper/REMOTE_CONTACTS.md#two-restricted-balances)
apply because both component diameters tend to zero. In particular,
the $x,z$ widths are one, and each of $X_*,Z_*$ contains differences
with $y$ components of both weak signs. In addition we have
$$
 \min_{p:\ x_p=x_{\min}} y_p\le y_-+1,\qquad
 \max_{p:\ z_p=z_{\max}} y_p\ge y_+-1 . \tag{4}
$$
Indeed at a nearby $A\setminus D$ rotation the $x$ width exceeds one.
Every $x$ minimizer must then be within one unit of the bottom.
Pass to a convergent subsequence of the material minimizers.
For $D\setminus A$ do the same with $z$ maximizers.
Thus the height range on each inner supporting face straddles the
corresponding threshold. Actual contacts at the threshold do not
follow from straddling alone.

### A common angular velocity

Choose a subsequence such that the unit axes of the shortest rotations
from $R_*$ to $R_j$ converge to a unit vector $(a,b,c)$ in world
coordinates. The tests at the switches give
$$
 b\,d_z-c\,d_y\le0\quad(d\in X),\qquad
 a\,d_y-b\,d_x\le0\quad(d\in Z). \tag{5}
$$
These follow by keeping the two material points fixed in each full
width test, dividing by the positive angle and taking the limit.

If $b\ne0$, at least one of three conditions holds,
$$
 e_x\in\operatorname{conv}X_*,\quad
 e_z\in\operatorname{conv}Z_*,\quad
 (e_x\in\operatorname{conv}X\ \land\ e_z\in\operatorname{conv}Z).
 \tag{6}
$$
To see this, for $Y=X,X_*$ write
$I(Y)$ for the values of $d_z$ in its convex hull at $d_y=0$.
Use $d_x$ instead for $Y=Z,Z_*$. All four intervals are nonempty.
Equation (5) puts $I(X)$ and $I(Z)$ on opposite weak sides of zero.
The two restricted balances require a pair with product nonnegative
in $I(X_*)\times I(Z)$ and also in $I(X)\times I(Z_*)$.
Consequently
$$
 (0\in I(X_*)\ \lor\ 0\in I(Z))
 \quad\text{and}\quad
 (0\in I(X)\ \lor\ 0\in I(Z_*)). \tag{7}
$$

If neither restricted interval contains zero then both full ones do.
This proves (6). Each convex combination giving the unit vector uses
only differences giving equality in (5). Thus, for example, a convex
combination giving $e_x$ uses only points on the $x$ maximum face
maximizing $bz-cy$ and points on the $x$ minimum face minimizing
the same form. These two extrema must be equal. The restriction to the
appropriate height window applies to every inner point when the
combination is from $X_*$. In each case two differences suffice,
since equality cuts the affine plane of the differences in a line.

If $b=0$ then at least one of $a,c$ is nonzero. For each nonzero
component the ordering from (5), the restricted overlap and (4)
give the following exact alternatives. Here $X^+,X^-,Z^+,Z^-$
are the four sets of material points on the named extremal faces.
$$
\begin{array}{ll}
 c>0:&\min y(X^+)=\max y(X^-)\ \ge y_-+1,\\
 c<0:&\max y(X^+)=\min y(X^-)=y_-+1,\\
 a>0:&\max y(Z^+)=\min y(Z^-)=y_+-1,\\
 a<0:&\min y(Z^+)=\max y(Z^-)\ \le y_+-1 .
\end{array} \tag{8}
$$
For example $c<0$ implies $y_r\le y_p$ for all $r\in X^+$,
$p\in X^-$. A restricted pair with $y_r-y_p\ge0$ forces equality
at $\max y(X^+)=\min y(X^-)$ with common value at least $y_-+1$.
The first inequality of (4) gives the reverse bound. For $a>0$
use $y_p\le y_s$ for all $p\in Z^+,s\in Z^-$, the restricted
opposite inequality and the second part of (4). The other signs
give the opposite ordering and again a restricted pair attaining
equality. In particular, strict overlap in the interiors of both full
pairs of height ranges forces $b\ne0$.

## Scope

If the volume [supremum](../../../results/orourke-3d-sofa/README.md)
is unattained, every maximizing body given by the compact limit has
one of these two obstructions. The conditions apply to arbitrary
compact connected bodies with the indicated relaxed placement.
They do not by themselves rule out either obstruction at the maximum.


## Formal check of the scalar projection step

[Directions.lean](Directions.lean) checks a stronger form of part 2 of
the lemma. The approximating points can be required to lie in
$T\setminus C$. The theorem `dense_slices` uses one dense set for all
functionals. The theorem `kernel` extracts unit limiting directions
in the kernel. The file uses a direct proof of the interval step.
A scalar function separated in value from its central value on the
sphere of a small closed ball must cover some open interval in that ball.
Otherwise two missing values around the central value would cut out a
nonempty proper clopen subset of the continuum. The application to
rotation labels and the face comparisons are written arguments.

Run from the repository root with the pinned Lean toolchain.

```sh
dir=research/orourke-3d-sofa/attainment
mkdir -p .lake/build/lib/lean
lake env lean -DwarningAsError=true -R "$dir" -o .lake/build/lib/lean/Directions.olean "$dir/Directions.lean"
tmp=$(mktemp -d)
lake env leanexport Directions -- OrourkeSofa.Directions.dense_slices OrourkeSofa.Directions.kernel > "$tmp/directions.ndjson"
toolbin=$(lean --print-prefix)/bin
"$toolbin/leanchecker" --from-export "$tmp/directions.ndjson"
"$toolbin/lean4lean" --import "$tmp/directions.ndjson"
```

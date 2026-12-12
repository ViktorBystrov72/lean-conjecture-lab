# Rotation contacts and ordinary attainment

A compact connected family of poses attains the
[series value](REMOTE_GRID.md) for $M\ge6$ in the
[relaxed problem](REMOTE_LIMIT.md). Its set of rotations
may fail to be path connected. Here we give geometric conditions under
which one can extract an ordinary passage, and obstructions required
for a failure of attainment. They use the contacts of **one limiting
body**, independently of the [block counts of approximating walks](REMOTE_ATTAINMENT.md).

**Conclusions.**

* Any maximizing body with a relaxed trace has a rotation with a
  balanced system of at most four active contacts. This can occur on
  one label, at a transfer or in the endpoint width tests.
* If a body with a relaxed trace has no ordinary passage between the
  designated rotations, then either one label has a nondegenerate
  continuum of balanced rotations or there is a limiting transfer
  rotation with two restricted balances and the face contacts in (4)
  below. In the latter alternative infinitely many distinct components
  of each label approach the same transfer rotation.
* Thus, to prove ordinary attainment it would suffice to find **one**
  relaxed maximizer for which both alternatives are excluded. Whether
  such exclusions hold remains open.

The first conclusion concerns an obstruction to **strict clearance**.
The second concerns an obstruction to **a path at unit width**. An
equilibrium on its own is compatible with an ordinary maximizing motion.

## Compact labels and a finite joining lemma

Let $B$ be a nonempty compact connected body with a relaxed passage.
It has diameter less than six by the
[relaxed diameter argument](REMOTE_LIMIT.md#a-diameter-bound-before-normalization).
Let $S$ be the compact connected rotation image of the trace. Fix its
entrance and exit rotations $R_0,R_1$. Use
[the two costs](REMOTE_NORMALIZATION.md#two-tests-on-rotations) to put
$$
 A=\{R\in SO(3):L(R,B)\le1\},\qquad
 D=\{R\in SO(3):U(R,B)\le1\}.
$$
They are compact. The slab cover gives $S\subseteq A\cup D$, with
$R_0\in A$, $R_1\in D$. Their intersection $K=A\cap D$ is exactly
the set where both $x,z$ widths fit. A finite chain of paths, each in
one label, from $R_0$ to $R_1$ yields a physical passage by the support
placements. One may prepend or append a constant arc to ensure the
required labels. The paths are allowed to leave $S$.

**Finite joining lemma.** Suppose every connected component of each
label is path connected. If $S\cap K$ is covered by finitely many
components of $A$ or $D$ in total, such a chain exists.

To prove this, color a rotation red if it is reachable from $R_0$ by
such a finite chain, and blue otherwise. The color is constant on each
component of either label. Suppose $R_1$ is blue. The two color classes
on $S\cap K$ are closed, since the components in the finite cover are
closed. Add $R_0$ to the red marks and $R_1$ to the blue marks. Denote
the resulting compact sets by $F,G$.

In the compact Hausdorff space $A$, each red mark in $A$ has a clopen
neighborhood missing $G\cap A$. Indeed its connected component is
the intersection of all its clopen neighborhoods. Compactness of
$G\cap A$ reduces the intersection to a finite one for this avoidance.
A finite union covers all red marks in $A$ and still misses the blue
ones. This gives a partition of $A$ into two closed pieces respecting
the marks. Do the same for $D$. The partitions agree on $S\cap K$.
The two unions of like colors therefore separate $S$, a contradiction.

[RemoteLabelPaths.lean](../../../ConjectureLab/Orourke/RemoteLabelPaths.lean) proves this lemma in any
Hausdorff space. The proof also works when the two color classes are
known to be closed on the switches by another argument. In particular,
if all label components are path connected but the endpoints cannot be
joined, at some $R_*\in S\cap K$ switches of the opposite color approach
$R_*$.

## Active rotations

Use the current world coordinates of the points, omitting translations.
Write $e_x,e_y,e_z$ for the world coordinate vectors. Every branch of
a labeled test is an inequality $e_i\cdot d\le1$ for an ordered
difference $d=R(p-q)$, and there are singleton tests and two-branch
tests. Explicitly, with all material indices independent,
$$
\begin{array}{lll}
 A: & z_r-z_p\le1,& (x_r-x_p\le1)\ \lor\ (y_p-y_s\le1),\\
 D: & x_r-x_p\le1,& (z_p-z_s\le1)\ \lor\ (y_r-y_p\le1).
\end{array} \tag{1}
$$
A branch is **active** if its value is one and, for a two-branch
test, the other value is at least one. Count both branches at a tie.
The same convention applies to pairs of full width tests, which
use singletons only. At a feasible rotation $R$ take the set of
vectors
$$
 \mathcal T(R)=\{d\times e_i:\ e_i\cdot d\le1\text{ is active}\}.
$$
An infinitesimal angular velocity $\omega$ differentiates the branch
value to $\omega\cdot(d\times e_i)$. Call the rotation **balanced**
for the test family if
$$
 0\in\operatorname{conv}\mathcal T(R). \tag{2}
$$
By Carathéodory's theorem this amounts to at most four nonnegative
weights summing to one with weighted vector sum zero. The active
indices form a compact set, as do their vectors. The set of balanced
rotations for each family is closed, by passing to limits of four
contacts and their weights, padding by repetitions as needed.

### Local paths at an unbalanced rotation

Outside (2) there is a common strictly decreasing angular velocity
for all active branches, by strict convex separation. With no active
branch the tests are already strict. Write $F_t(R')=\exp(t[\omega]_\times)R'$
for the flow of such a velocity acting on the left.

For some neighborhood of $R$ and $\delta>0$, every feasible $R'$ in
that neighborhood satisfies every test strictly along $F_t(R')$ for
$0<t\le\delta$. Here is the uniformity argument. There are $\eta>0$
and a neighborhood on which a branch with value in $[1-\eta,1+\eta]$
and companion at least $1-\eta$ has derivative less than $-\eta$.
The companion proviso is omitted on singletons. Otherwise compactness
of the indices would give an active branch at $R$ with nonnegative
derivative. Shrink the initial neighborhood and $\delta$ so that the
flow stays in this neighborhood and all values change by less than
$\eta/3$ in absolute value. If a branch starts below $1-\eta/2$ it
stays strict. Otherwise, in a test with no such branch, select a
branch initially at most one. Its derivative remains negative on the
whole short arc, proving the claim.

A small ball in a rotation chart around $F_\delta(R)$ lies in the
strict set. Shrink the starting neighborhood so that all endpoints
lie in that ball. All feasible points sufficiently near $R$ can now
be joined to each other inside the label, using strict paths except
possibly at their endpoints. These paths can be confined to any
prescribed neighborhood of $R$ by starting with a sufficiently small
$\delta$. In particular there is a relatively open neighborhood of
$R$ contained in its path component, with the same assertion in any
smaller surrounding open set.

### A necessary equilibrium at a maximizing trace

Suppose the following families were unbalanced everywhere indicated.

* The label tests at all rotations of $S$ carrying the respective label.
* Both full $x,z$ widths together at every rotation of $S\cap K$.
* Both full $y,z$ widths at $R_0$ and both full $x,y$ widths at $R_1$.

Let $A^-,D^-$ denote the open sets where the corresponding costs are
strictly below one. Group their points by finite chains of paths in
these two open sets. The local flow argument assigns every $R\in S$
a unique nearby group. For a single label all sufficiently close strict
points of that label are joined by strict paths and exist arbitrarily
close. At a switch the two groups coincide since strict $x,z$ widths
occur arbitrarily close, giving points of both strict labels. These
assignments are locally constant on $S$. Indeed, labels absent at $R$
are absent in some neighborhood by closedness, and at nearby points
one can choose strict approximations inside the neighborhoods just
constructed for $R$.

By connectedness the group is constant on $S$. It includes strict
entrance and exit rotations arbitrarily close to the designated ends,
by the two endpoint assumptions. There is consequently a finite chain
with a uniform positive margin in all the selected tests, including
the endpoint widths. Enlarge $B$ slightly by homogeneity, keeping its
diameter below six. The chain gives an ordinary passage of that enlarged
body. This contradicts maximal volume since the common supremum is
positive. Thus at least one of the indicated families is balanced.

## From exceptional rotations to path components

Let $T$ be either label. Suppose its balanced set contains no
nondegenerate continuum (no compact connected subset with two distinct
points). Then

1. every connected component of $T$ is path connected, and
2. for each $\varepsilon>0$ only finitely many components of $T$
   have diameter at least $\varepsilon$.

Here and below take the Euclidean distance between matrices. For the
second assertion, a sequence of distinct large components would have a
Hausdorff limit along a subsequence. The limit would be connected with
diameter at least $\varepsilon$. At any unbalanced point of this limit
a neighborhood in $T$ belongs to just one component, which excludes
convergence of the other components there. The entire limit would
therefore be balanced.

For the first assertion let $C$ be a component of $T$. Suppose $C$ fails
to be locally connected. Then at some $x\in C$ the component of $x$ in
a relatively open neighborhood is not a neighborhood of $x$ in $C$.
Choose $r>0$ with $J=C\cap\overline B(x,r)$ inside that neighborhood.
The component of $x$ in $J$ is still not a neighborhood. There are
points $x_j\to x$ in pairwise different components $C_j$ of $J$ other
than the component of $x$, since each component is closed.

Each $C_j$ meets the sphere of radius $r$. Indeed a component missing
the sphere has a clopen neighborhood in $J$ avoiding the sphere, by
the compact separation argument above. That neighborhood is also
clopen in $C$, impossible since $C$ is connected and the sphere in
$C$ is nonempty. The latter follows from connectedness and $C\ne J$.
Pass to a Hausdorff limit of $C_j$. It contains $x$ and meets the
sphere. Every point of this limit strictly inside the ball is balanced:
at an unbalanced point the local paths can be confined to the ball
and belong to $C$, so they would join points of distinct $C_j$ in $J$.
Apply the same sphere argument to this limit at radius $r/2$. The
component of $x$ in the smaller closed ball is a nondegenerate
continuum of balanced points, a contradiction. Thus $C$ is locally
connected. A compact connected locally connected metric space is path
connected by the Hahn–Mazurkiewicz theorem.

This proof only uses compactness of the hyperspace of nonempty compact
subsets of a compact metric space, preservation of connectedness under
Hausdorff convergence, and the local joining property proved above. It
allows infinitely many small components. A countable balanced set, for
example, cannot contain a nondegenerate continuum.

## The exceptional transfer alternative

Suppose the endpoints admit no finite chain, and neither label has a
nondegenerate continuum of balanced points. Both conclusions of the
previous section hold. By the finite joining lemma the switches in
$S\cap K$ cannot be covered by finitely many label components. Choose
$R_j$ there successively, avoiding both components at every previously
chosen point. Passing to a subsequence gives $R_j\to R_*\in S\cap K$.
The two components of $R_j$, one in each label, have diameters tending
to zero. In particular **no fixed nontrivial short rotation arc can
start at all sufficiently late $R_j$ within one label**. An arc of
fixed nonzero rotation angle would have a positive endpoint distance
independent of its starting rotation.

Write coordinates now at $R_*$. Form the following compact sets of
ordered differences, using the full extremal heights $y_-,y_+$:
$$
\begin{aligned}
 X&=\{r-p:x_r-x_p=1\},&
 X_*&=\{r-p:x_r-x_p=1,\ y_p\ge y_-+1\},\\
 Z&=\{p-s:z_p-z_s=1\},&
 Z_*&=\{p-s:z_p-z_s=1,\ y_p\le y_+-1\}.
\end{aligned} \tag{3}
$$
All differences in (3) are between rotated points of the body.
The subscript on $X_*,Z_*$ restricts the end on the inner side of
the respective gate in (1).

### Contacts on opposite faces

Both $X_*,Z_*$ are nonempty, both transverse widths are exactly one,
and
$$
 \min_{d\in X_*}d_y\le0\le\max_{d\in X_*}d_y,\qquad
 \min_{d\in Z_*}d_y\le0\le\max_{d\in Z_*}d_y . \tag{4}
$$

For $X_*$ rotate around the world $z$ axis. The full $z$ width is
preserved. Every $x$ branch starts at most one since $R_j\in K$.
For either choice of sign a rotation through twice the arctangent of
$t\in[0,1]$ gives the new difference
$$
 \frac{(1-t^2)(x_r-x_p)+2t\,D}{1+t^2},
 \qquad D=\pm(y_r-y_p).
$$
It cannot exceed one unless $D>0$. For each sign the diminishing
component diameters force failures of the lower test at parameters
tending to zero. Otherwise the entire short arc up to some fixed
positive parameter would be feasible. At each failure select an
ordered triple violating both branches. Pass to a subsequence in the
compact triple space. In the limit $x_r-x_p=1$, $y_p-y_s\ge1$ and
$D\ge0$. The two signs give (4). For $Z_*$ use rotations around $x$
on the upper label, giving the same argument with $z_p-z_s$ and
$D=\pm(y_p-y_s)$.

Equivalently the interval spanned by the heights of the $x$-maximum
face meets that of the part of the $x$-minimum face at height at least
$y_-+1$. The interval of the $z$-minimum face meets that of the part
of the $z$-maximum face at height at most $y_+-1$. These are statements
about intervals of heights. The contact subsets themselves can be
disconnected.

[RemoteSwitchContacts.lean](RemoteSwitchContacts.lean) proves the
rational rotation identity and the compact-index passage from arbitrarily
small failures to a limiting contact of the required sign. It applies
with the parameter space of rotations and the compact space of triples.

### Two restricted balances

At the same limiting switch both of the following conditions hold:
$$
\begin{aligned}
0&\in\operatorname{conv}\big(
 \{d\times e_x:d\in X_*\}\cup\{d\times e_z:d\in Z\}\big),\\
0&\in\operatorname{conv}\big(
 \{d\times e_x:d\in X\}\cup\{d\times e_z:d\in Z_*\}\big).
\end{aligned} \tag{5}
$$
In each condition at most four contacts suffice. The first uses
only restricted $x$ contacts in addition to the $z$ slab. In
particular it requires no torque from a $y$ branch at a tie.

If the first condition fails, select a velocity strictly decreasing
all the indicated branches. Its flow from $R_j$ remains in $A$ for a
uniform short time. To see this directly, suppose failures occur at
times going to zero. Pass to a subsequence of offending slab pairs
or gate triples. A slab failure has a limiting active $z$ contact.
A gate failure has a limiting $X_*$ contact because the $x$ branch
started at most one and both branches end above one. In either case
the indicated coordinate difference started at most one and ended
above one. The mean value theorem and continuity of the derivative
give a nonnegative derivative at the limiting contact, a contradiction.
The second condition follows with the labels exchanged. If either
vector family in (5) has empty convex hull, the same argument permits
any nonzero velocity.

For a scalar version, take convex averages of members of $X_*$ with
average $y$ component zero. Their possible average $z$ components form
a compact interval $I(X_*)$. Define $I(X)$ likewise, and for $Z_*,Z$
interchange $x$ and $z$. All four intervals are nonempty by (4).
The first balance in (5) says there are $u\in I(X_*)$, $v\in I(Z)$
with $uv\ge0$. Indeed the two families of torque vectors are
$(0,d_z,-d_y)$ and $(d_y,-d_x,0)$. With total weight $\alpha$ on the
first family, the middle coordinates balance exactly when
$\alpha u=(1-\alpha)v$. This is solvable for $0\le\alpha\le1$ exactly
under that sign condition, including zero weights. The second balance
uses $I(X)$ and $I(Z_*)$.

## Consequence for the supremum

If the [series value](REMOTE_LEAN.md) is unattained by ordinary passages,
**every** relaxed maximizer satisfies one of the two obstructions:
a nondegenerate continuum of single-label balances, or a transfer with
(3)–(5) which is approached by switches in pairwise distinct shrinking
components of both labels. A single balanced frame without this
accumulation does not establish the second obstruction. These necessary
conditions do not prove that either obstruction occurs at the supremum.

The two formal modules are independent of the proof of the series.
They check the finite joining lemma and the contact extraction, while
the compactness, local flow and torque arguments here are written proofs.

```sh
u=results/orourke-3d-sofa/upper
lake build ConjectureLab.Orourke.RemoteLabelPaths
lake env lean -DwarningAsError=true "$u/RemoteSwitchContacts.lean"
```

# An integer series for the distant-turn supremum

Let $V$ denote the supremum of volumes in the [original distant-turn
problem](../SOURCES.md), with free final orientation and any fixed clear
length $M\ge6$. Define integers $A_n$ by the finite graph below. Their
definition only needs integers, comparisons and finite sets. It has
no real motion, continuous optimization, or traversal oracle as an input.

For **arbitrary positive lengths** a [second grid](REMOTE_ENCLOSURES.md)
uses doubled cubes and a direct corridor test. Its integers $B_n(M)$
approximate the one-sided limits. The $A_n$ below have the stronger
pointwise error estimate for distant turns.

**Theorem.** For every positive integer $n$,

$$
\boxed{\qquad
\frac{A_n}{(n+4)^3}\ \le\ V\ \le\ \frac{A_n}{n^3},
\qquad A_{2n}\le8A_n .\qquad} \tag{1}
$$

[RemoteSeries.lean](../../../ConjectureLab/Orourke/RemoteSeries.lean) proves (1) and (2) in the
matrix model of continuous rigid motions with free endpoint rotations.
See the [proof guide](REMOTE_LEAN.md) for the integer implementation,
the formal definition of the problem and independent replay commands.

The left endpoint is the volume of an explicitly constructible connected
polycube with a continuous passage for every $M\ge6$. In particular, with
$D_j=8A_{2^{j-1}}-A_{2^j}$,

$$
\boxed{\displaystyle V=6-\sum_{j=1}^{\infty}\frac{D_j}{8^j},
\qquad D_j\in\mathbb Z_{\ge0}.} \tag{2}
$$

After $k$ terms the error is between zero and
$6[1-(2^k/(2^k+4))^3]\le72/2^k$. The first deficit is $D_1=4$,
so the first two upper sums are $6$ and $11/2$. The
[third and fourth grids](REMOTE_THIRD.md) give $A_3=120$ and
$245\le A_4\le248$, hence $104\le D_2\le107$. Level three enters
[a series based on mixed integer factors](REMOTE_MULTIPLES.md).
These coarse numbers
are checks on the series. The [independent numerical bounds](../README.md#numerical-bounds)
are much tighter. Formula (2) is an effective exact representation. The
[26-direction theorem and finite sums](REMOTE_HEIGHTS.md) give its
coefficients by arithmetic and comparisons in $2^{O(n^2)}$ bit operations
and polynomial space. The complexity is too large for routine numerical
evaluation. An [alternative series](REMOTE_DIGITS.md) uses signed binary
digits in $\{-1,0,1\}$, with a Lean proof of its arithmetic formula
and truncation error. [Ordinary attainment](REMOTE_ATTAINMENT.md) remains open.

The same finite maximizing set gives both sides of (1), with a
specified error at every level. The proof works by controlling the
change in the wall tests under two independent roundings. It does not
assume a modulus of continuity for an unknown optimum.

## Definition of the integers

All point indices in this definition are unscaled. Take the integer box

$$
G_n=\{0,\ldots,6n-1\}\times\{0,\ldots,n-1\}^2.
$$

Join distinct indices at coordinatewise distance at most one. Use any
nonempty connected selection $S\subseteq G_n$. The 26 possible neighbors
include the edges and vertices at which closed cubes can touch.

Set $m=80n$. A rotation cell has one fixed coordinate of a quaternion
equal to $m$ or $-m$. The other three center coordinates are odd integers
from $-m+1$ to $m-1$. Each of those three coordinates is allowed to vary
in the closed interval of radius one about its center. Identify antipodal
cells. There are $4m^3$ cells. Two cells meet when their four coordinate
intervals intersect coordinatewise after a single common choice of sign
on one cell. A cell meets itself.

For the center $q=(a,b,c,d)$ put $N=a^2+b^2+c^2+d^2$ and use the
following integer matrix:

$$
H(q)=\begin{pmatrix}
a^2+b^2-c^2-d^2&2(bc-ad)&2(bd+ac)\\
2(bc+ad)&a^2-b^2+c^2-d^2&2(cd-ab)\\
2(bd-ac)&2(cd+ab)&a^2-b^2-c^2+d^2
\end{pmatrix}.
$$

Write $X_i,Y_i,Z_i$ for $H(q)i$ at $i\in S$. Set $T=(n+2)N$.
Keep a vertex for each cell and each label that passes its test:

| Label | Conditions |
| --- | --- |
| $L$ | $\max Z-\min Z\le T$, and at every $i$, either $\max X-X_i\le T$ or $Y_i-\min Y\le T$ |
| $U$ | $\max X-\min X\le T$, and at every $i$, either $Z_i-\min Z\le T$ or $\max Y-Y_i\le T$ |

All extrema use that same $S$. Every rejection has a witness of at most
three indices. Link any two retained vertices whose cells meet, including
vertices of different labels. Start at a retained $L$ cell containing
$(m,0,0,0)$ up to sign. A terminal vertex is a retained $U$ cell for
which $\max Y-\min Y\le T$. Call $S$ accepted if a graph walk connects
a start to a terminal. Define $A_n$ to be the largest cardinality of an
accepted $S$. A single index always works, as the facet cells cover
the pole. The two labels there are adjacent.

This is a finite combinatorial prescription. For example, enumerate subsets
in decreasing cardinality, check material connectivity, then check graph
reachability. At most $2^{6n^3}$ subsets and $8(80n)^3$ labeled vertices per
subset suffice. All vertex tests use integers of $O(\log(n+1))$ bits.
One can take the first successful subset and a shortest successful walk,
breaking ties lexicographically, to specify one family of witnesses.
The [integer formula](REMOTE_HEIGHTS.md#a-finite-arithmetic-coefficient)
uses the largest nonzero digit of a finite sum. It gives the same $A_n$
without including a discrete maximization in the definition.

## The geometric estimate behind both directions

Represent a material index $i$ by the center $p_i=(i+(1/2,1/2,1/2))/n$
of its closed cube of side $1/n$. These cubes tile
$P=[0,6]\times[0,1]^2$, whose diameter is $\sqrt{38}$.
The common half-step translation does not affect any test.
After division by $nN$, the two vertex tests are exactly (3) in the
[translation-free criterion](REMOTE_NORMALIZATION.md#two-tests-on-rotations)
on the centers, with tolerance $1+2/n$.

For a nonzero quaternion $q$ let $R(q)=H(q)/N$. This is conjugation on
imaginary quaternions by $q/\|q\|$. The usual axis-angle parametrization
$(\cos(\alpha/2),u\sin(\alpha/2))$ covers all proper rotations, and two
unit quaternions giving the same rotation differ only by sign: their
quotient commutes with every imaginary quaternion, hence is real.
The boundary of the coordinate cube represents the same directions
after radial projection. Consequently the rotation images of two
cells intersect exactly under the integer intersection test above.

For $q,r$ on this boundary and $u=q/\|q\|$, $v=r/\|r\|$, the identity

$$
\|q-r\|^2=(\|q\|-\|r\|)^2+\|q\|\|r\|\|u-v\|^2
$$

gives $\|u-v\|\le\|q-r\|/m$. Subtract $u w\bar u$ and $v w\bar v$
by inserting $v w\bar u$. Multiplicativity of quaternion norm gives

$$
\|(R(q)-R(r))w\|\le 2\|q-r\|\|w\|/m.
$$

From the center to any point of a rotation cell, $\|q-r\|\le\sqrt3$.
Changing a material pair from cube centers to any two points in their
respective cubes changes its difference by norm at most $\sqrt3/n$.
Using the diameter of $P$ for the remaining rotation error, **each signed
coordinate difference** changes by at most

$$
\frac{\sqrt3}{n}+\frac{2\sqrt3\,\sqrt{38}}{80n}
=\frac{\sqrt3+\sqrt{114}/40}{n}<\frac2n . \tag{3}
$$

Indeed $\sqrt3<1733/1000$ and $\sqrt{114}<267/25$.
The estimate is uniform over the entire cell and the entire cubes.
Minima, maxima and the two-arm disjunction preserve this error bound.
Equivalently, transfer any pair or triple of test points to the other
set and use the same winning inequality for that tuple. One must keep
the slab inequality as well as the disjunction.

## From every passage to a finite upper bound

Identify material coordinates with those at the actual entrance, up to
translation. The two transverse widths are at most one and the
[diameter bound](REMOTE_NORMALIZATION.md#a-short-diameter-argument-for-the-distant-case)
is less than six, so we may place the body $B$ in $P$ with entry rotation
the identity. Take all closed cubes of the tiling that meet $B$. Their
indices are connected: a split into two nonadjacent families would split
$B$ between two disjoint closed sets. Their number $s$ satisfies
$|B|\le s/n^3$.

At any rotation visited, at least one of the two
[slab tests](REMOTE_NORMALIZATION.md#two-tests-on-rotations) holds on
the body. Every cell containing this rotation is retained with that
label by (3), choosing for each cube a point of $B$ in it. Thus the
retained rotation images give a finite closed cover of the connected
trace. The initial lower vertex and an upper vertex at the actual exit
are connected by a graph walk. Otherwise the reachable and unreachable
families, both closed, would split the trace. The latter vertex also
passes the terminal height test by (3). Thus $s\le A_n$. This direction
uses only connectedness of the trace together with the slab condition,
including the end placements.

The argument does not limit the speed, roll, pitch, number of visits,
or geometric complexity of the original body or motion.

## From a finite witness to a whole continuous passage

Take an accepted set $S$ of size $s$ and a graph walk witnessing it.
In each pair of consecutive cells choose a common quaternion up to sign.
Such a point can be chosen with integer coordinates by taking the larger
lower endpoint in each coordinate. In each cell travel linearly from the
entering junction to the center, then to the leaving junction. Begin at
$(m,0,0,0)$ and finish at the last center. A sign change of the next
representative does not change its rotation. Every segment stays in its
closed facet and is bounded away from zero. Thus the represented rotations
are continuous, with rational functions on each segment.

Use the union of all the selected **closed cubes**, not just their centers.
It is compact and connected. Throughout each segment (3) raises the test
bound at most from $1+2/n$ to $1+4/n$. Scale the material by
$\sigma=n/(n+4)$. All tests now hold at unit width by homogeneity.
The diameter of the scaled union is at most $\sqrt{38}<M+2$.
Apply the appropriate support placement (4) of
[the normalization proof](REMOTE_NORMALIZATION.md#two-tests-on-rotations)
at every time. The coordinate extrema are continuous, and for these cubes
they are extrema of finitely many moving vertices. At each label change
both tests hold at the junction. Both transverse widths are then at most
one and the whole straight height move fits. At the initial identity the
two transverse widths already fit by the material box. At the terminal
center the height test and the upper label suffice. Append the axial
entry and exit slides described in that proof.

This constructs an ordinary passage of volume $s/(n+4)^3$. The procedure
works in every $K_M$ with $M\ge6$ using the very same solid. No limit of
paths is used to obtain these passages.

## Refinement, the series and equality

Map each material cell at level $2n$ to its parent at level $n$ by
coordinatewise integer division of its index by two. Scale a fine
quaternion face by $1/2$ into the coarse coordinates and take its parent
on that face. The fine intervals fit in their parents because the grids
subdivide exactly. Shared points, incidence with the identity and
antipodal equivalence are preserved.

The center-to-parent changes in both grids are half those in (3).
Consequently the test bound $1+1/n$ at level $2n$ becomes at most
$1+2/n$ at level $n$, including the terminal test. For every selected
parent one can use any of its selected children in a test. The parent
set is connected and has at least $s/8$ members. This proves
$A_{2n}\le8A_n$.

Put $U_n=A_n/n^3$. The two inequalities in (1) give

$$
0\le U_n-V\le U_n[1-(1+4/n)^{-3}]\le72/n
$$

by $U_n\le6$ and $(1+x)^{-3}\ge1-3x$ for $x\ge0$.
The same error bounds the shortfall of the constructed volume.
The identity $U_{2^{j-1}}-U_{2^j}=D_j/8^j$ now proves (2) by telescoping.
In particular the sequence of scaled maximizing polycubes converges
**in volume** to the universal upper bound. This does not assert that
those solids or their parametrized motions converge. A separate
[nested construction](REMOTE_LIMIT.md) gives one compact connected body
of volume $V$ for which **every** strict contraction passes at all lengths
$M\ge6$. It has a compact connected set of legal poses joining the arms
at full scale.

For any passing body let $s_n(B)$ count its occupied material cubes after
one fixed entry normalization. The decreasing dyadic outer covers
intersect in $B$, so their volumes tend to $|B|$. Thus the exact equality
condition for a passing body is

$$
\lim_{j\to\infty}\frac{A_{2^j}-s_{2^j}(B)}{2^{3j}}=0.
$$

Equivalently, $0\le A_n-s_n(B)\le72n^2$ at **every** scale. Necessity
follows from (1), and sufficiency follows by division by $n^3$ along
the dyadic subsequence. [RemoteEquality.lean](../../../ConjectureLab/Orourke/RemoteEquality.lean)
proves both implications. A stronger local
geometric restriction follows from (3) of the normalization proof:
for $B_r=B+\overline{B}(0,r)$ every coordinate difference can grow by
at most $2r$. The original labeled arcs therefore pass the tests for
$B_r/(1+2r)$, including the endpoint widths. Its diameter is bounded by
$(\sqrt{33}+2r)/(1+2r)<6$. Consequently

$$
|B_r|\le(1+2r)^3 V.
$$

At equality $|B|=V$ this gives
$\limsup_{r\downarrow0}(|B_r|-|B|)/r\le6V$.
Moreover a maximizing passage cannot have a common strict slack in
both endpoint width tests and every active label test: one could enlarge
the body slightly with the same rotation arcs and insert the same types
of translations. These conditions do not imply path connectedness of a
limiting family of admissible poses. The [relaxed maximum](REMOTE_LIMIT.md)
and ordinary attainment are different questions. The
[block-count criterion](REMOTE_ATTAINMENT.md) characterizes ordinary
attainment by a uniformity property of near-maximal finite witnesses.
[Height closure](REMOTE_HEIGHTS.md#a-closure-that-preserves-corridor-membership)
also gives a saturation condition for any maximizing body.

## First two coefficients

The witnesses in [remote_grid.py](poses/remote_grid.py) are simple.
For $n=1$ retain all six sites. For $n=2$ retain all 48 except
$(i,0,k)$ with $i\in\{0,11\}$, $k\in\{0,1\}$. In both cases use
these consecutive lists of centers, with each free parameter taking
the odd values indicated:

| Label | Centers | Order |
| --- | --- | --- |
| $L$ | $(m,1,1,d)$ | $d=1,3,\ldots,m-1$ |
| $L$ | $(m,b,b,m-1)$ | $b=3,5,\ldots,m-1$ |
| $U$ | $(a,m,a,m-1)$ | $a=m-1,m-3,\ldots,1$ |

The integer checks include shared cell junctions, both endpoint
conditions and material connectivity. They give $A_1=6$ and $A_2\ge44$.

To exclude 45 sites it suffices to ignore material connectivity. Every
larger selection contains 45 and the tests pass to subsets.
A 45-site selection contains at least one complete row of length 11
parallel to the entrance axis, since there are four disjoint rows.
Let $(X,Y,Z)=R(q)e_x$ now denote the **unit** first column.
At every lower vertex $|Z|\le4/11$ and at every upper vertex
$|X|\le4/11$. Two meeting cells have center columns at distance at most
$4\sqrt3/160$ by the rotation estimate. Thus the last lower center before
the first change of label has $X<1/2$. There $X-|Y|<0$ by the unit
column and the bound on $Z$. At the start $X-|Y|>0$ by proximity to
the identity. The change of $X-|Y|$ in one step is at most
$4\sqrt6/160<1/16$. Some lower center must therefore satisfy

$$
11|Z|\le4,\qquad 32\,|X-|Y||\le1. \tag{4}
$$

[The second-level cut](poses/remote_grid_second.cpp) enumerates all
$16\,384\,000$ antipodal cells. Exactly $62\,728$ pass (4).
For each such cell, if a pair or triple violates the lower test,
branch on deleting one of its members. Fill any unused part of the
three-deletion budget in all ways. This leaves **84** distinct candidate
sets. For each, exhaust the lower graph from all eight identity cells.
Across the candidates there are $23\,260\,280$ reachable lower vertices
counted with multiplicity. None has $X\le1/2$. This proves $A_2=44$.
The enumeration uses signed 32-bit quantities of magnitude below
$10^8$ for coordinates, cut comparisons and cell indices. Masks and
the total count use unsigned 64-bit integers.

Run from the repository root with Python 3.9+ and a C++17 compiler:

```sh
u=results/orourke-3d-sofa/upper
python3 "$u/poses/remote_grid.py"
python3 "$u/poses/remote_motion.py"
python3 "$u/poses/test_remote_grid.py" -v
python3 "$u/poses/test_remote_heights.py" -v
python3 results/orourke-3d-sofa/verify.py
```

[remote_motion.py](poses/remote_motion.py) evaluates the decoded rigid
motion at rational times. The first four examples have 240, 480, 720 and 1368
segments, respectively.
[test_remote_grid.py](poses/test_remote_grid.py) independently tests
**every time** of these segments by bounding all homogeneous quadratic
Bernstein controls for each cube, including the end slides and another
example with a return across the transfer. It also checks the complete
intersection graphs on two smaller quaternion lattices.

The formal proof of $A_1=6$ in [RemoteFirst.lean](../../../ConjectureLab/Orourke/RemoteFirst.lean)
uses the two signed quaternion arcs $(1,0,0,t)$ and $(1,t,-t,1)$ for
$0\le t\le1$. On the first arc the transported axis has nonnegative
$x,y$ components and zero $z$ component. On the second it has zero
$x$ component and nonnegative $y,z$ components. The six sites form a
row of length five. Split it at the midpoint. The appropriate branch
of each elbow test has a difference at most $5/2$ on its half, and
moving to the cell center preserves the relaxed tests. This gives a
direct proof independent of the program examples.

The [Lean theorem](REMOTE_LEAN.md) uses signed cells with literal
intersections. Each walk above lifts by choosing the sign at each
junction. The reverse projection forgets signs. Both conventions give
the same coefficients. Only the numerical assertion $D_1=4$ uses the
second-level cut enumeration in this argument. The
[later coefficients](REMOTE_THIRD.md) use separate enumerations.

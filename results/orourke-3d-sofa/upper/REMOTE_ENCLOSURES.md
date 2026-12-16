# Finite enclosures at every positive clear length

For a positive rational gap $M$, the **same integer graph** gives
upper bounds converging to the relaxed maximum $W(M)$ and open
passages with volumes converging to $O(M)$. No separation assumption
on the two turns is needed. In particular this applies at $M=4$.

The direct limits might differ at an exceptional length. There is
an effective uniform approximation to a different quantity, the
[critical length](REMOTE_FRONTIER.md) for a prescribed normalized
volume. The graph also gives finite upper and lower step functions
enclosing all three normalized values on the whole length axis with
integrated error at most $153/n$ in the coordinate $x=M/(M+1)$.

The algorithms have very large finite search spaces. They give no
useful numerical improvement on the [direct geometric estimates](../README.md#numerical-bounds)
at the first two resolutions. We do not assume an unknown modulus
of continuity for $V(M)$.

The [time tables](REMOTE_TIMED.md) use the same material grid with
sampled poses and a single sequence of bounds on changes of pose.
They test ordinary membership at the exact target. In particular
the estimates here provide the targets for testing ordinary
attainment of the relaxed maximum.

## The graph

Use a positive integer $n$. Take the [material indices, quaternion
cells and integer matrix](REMOTE_GRID.md#definition-of-the-integers)
of the distant problem, with **two changes**. Double the material
coordinates and test the actual corridor at every vertex. There are
no turn labels.

* Choose a nonempty 26-connected subset $S$ of
  $\{0,\ldots,6n-1\}\times\{0,\ldots,n-1\}^2$. Its closed cubes have
  side $2/n$, lower corners $2i/n$, and centers $(2i+\mathbf 1)/n$.
* Put $m=80n$. A cell center $q$ has one entry $\pm m$. The remaining
  entries are odd and strictly between $-m$ and $m$. Keep the first
  indicated coordinate fixed and vary each free entry by at most
  one. A common sign change is allowed. These closed boxes represent
  rotations by $R(q)=H(q)/N$, $N=|q|^2$.
* For $i\in S$ use $(X_i,Y_i,Z_i)=2H(q)i/(nN)$, dropping a translation
  common to all centers. Write subscripts $+,-$ for maxima and minima.
  Put $e=4/n$, $w=1+2e$,
  $P=\{i:X_+-X_i>w\}$ and $Q=\{i:Z_i-Z_->w\}$.

Retain a vertex exactly when the following applicable tests hold.

| When | Required comparison |
| --- | --- |
| Always | $Y_+-Y_-\le M+2+2e$ |
| $P\ne\varnothing$ | $\max_P Y-Y_-\le w$ |
| $Q\ne\varnothing$ | $Y_+-\min_Q Y\le w$ |
| Both nonempty | $\min_Q Y-\max_P Y\ge M-2e$ |

At a start the cell contains the pole $(m,0,0,0)$ up to sign and the
$Y,Z$ widths are at most $w$. At an end the $X,Y$ widths are at most
$w$. Join any two retained cells meeting coordinatewise after one
common choice of sign. A walk of length zero is allowed. Let $B_n(M)$
be the largest cardinality of a choice $S$ admitting a walk from a
start to an end. The choice of a single site always works. Define
$$
 U_n(M)=8B_n(M)/n^3,\qquad \rho=1+16/n,\qquad L=(M+1)/\rho-1.
$$

All tests use rational arithmetic and can be implemented by clearing
positive denominators. In particular, for a fixed selection and cell
the possible positive $M$ form an interval, possibly empty. Its
lower end comes from the first test and its upper end from the last
test. Either inclusion can change as the gap varies.

**Translation elimination.** The four tests are equivalent to a
translation of these centers into the padded region
$$
 \begin{gathered}
 x\le1+e,\quad -e\le y\le M+2+e,\quad z\ge-e,\\
 (x\ge-e\ \lor\ y\le1+e),\qquad
 (z\le1+e\ \lor\ y\ge M+1-e).
 \end{gathered}                                                    \tag{1}
$$
Press to $x_+=1+e$ and $z_-=-e$. This preserves the alternatives.
The middle translation can then be any value between
$$
 \max\{-e-Y_-, M+1-e-\min_QY\}
 \quad\text{and}\quad
 \min\{M+2+e-Y_+, 1+e-\max_PY\}.
$$
Omit terms with empty index sets. Comparing the two lower with the
two upper endpoints gives exactly the four tests. Each failed test
has a witness of at most four indices. At entry replace the first
alternative by $y\le1+e$ and the second by $z\le1+e$. At exit require
$x\ge-e$ and $y\ge M+1-e$. Their translations can differ from the one
for (1). This gives the two pairs of width tests.

## The two directions

The basic inequalities, with $\mathcal V$ denoting ordinary volumes,
are
$$
 \boxed{\quad W(M)\le U_n(M)\le48,\qquad
   \rho^{-3}U_n(M)\in\mathcal V_L\quad\text{if } L>0.\quad}         \tag{2}
$$

**Uniform box.** The [diameter estimates](REMOTE_SEPARATION.md#from-distant-turns-to-a-shorter-corridor)
give $D^2\le33$ for $4M^2>41$ and $D^2\le(M+2)^2+50<81$ otherwise.
They apply also to compact connected traces. A volume-preserving
initial rotation makes the first placement a translation. Subtract
the three coordinate minima in that frame and compensate for this
change in each translation. The body is now in $[0,9]\times[0,1]^2$,
so in particular its volume is at most nine. The grid uses the larger
box $[0,12]\times[0,2]^2$ so that we can reuse the existing dyadic
material and quaternion partitions.

**Rounding.** For any point of a selected cube and any rotation in
a cell, replacing both by their centers, with translation unchanged,
costs at most $4/n$ in each world coordinate. For example, halve
the material coordinates and apply the
[rotation error estimate](REMOTE_GRID.md#the-geometric-estimate-behind-both-directions)
to the point and the origin, keeping zero fixed. The pair estimate
is $2/n$ before doubling. Both disjunctions in (1) survive if their
tolerance is increased by the coordinate error.

**Encoding.** Use all cubes meeting a relaxed maximizer. They are
connected even if some contacts are at corners only. For each legal
pose every cell covering its rotation passes the retained test, by
the first rounding. The two marked poses also give the endpoint tests.
The projected trace is connected. A finite closed cover by the rotation
cells must have a chain of intersecting cells linking the two marks,
since otherwise the two unions separate the trace after restriction to
cells meeting it. This gives the first inequality in (2). The other
upper bound just counts all $6n^3$ cubes.

**Decoding.** Choose a translation witnessing (1) in each visited
cell. With this translation the entire cubical body satisfies (1)
at every rotation of the cell with tolerance $\delta=2e$, by the
second rounding. Now use the affine world map
$$
           p\longmapsto \frac{p+\delta\mathbf 1}{\rho}.
$$
Here $\rho=1+2\delta$ and $\rho(L+1)=M+1$. Each wall of (1) becomes
the corresponding wall of the unit corridor at $L$. Use the material
cubes scaled by $1/\rho$, of side $2/(n+16)$. The starting placement
uses the entrance test and a further negative unit slide in $x$.
The final placement uses the exit test. Both are legal.

Follow straight quaternion segments inside each cell to a chosen
common point with the next cell. At any junction, including each
end, join the translations at the **same rotation** by the
[pressing and sliding construction](REMOTE_INTERIOR.md#an-interval-and-two-kinds-of-arcs).
This gives a continuous rigid passage of the stated volume. Checking
only the rotation endpoints would not suffice.

## Direct limits and the nonnegative series

Let $D_n(M)=\rho(M+1)-1$. Write $D_n^2$ for composition, and define
$$
 s_n(M)=\frac{U_n(M)}{(M+1)^3},\qquad
 l_n(M)=\frac{U_n(D_n^2(M))}{\rho^6}.
$$
With the [normalized functions](REMOTE_FRONTIER.md#one-common-boundary)
$g,f,h$ for open, ordinary and relaxed passage, (2) gives
$$
 h(M)\le s_n(M)\le f(L)\quad(L>0),\qquad
 f(D_n^2(M))\le s_n(D_n^2(M))\le f(D_n(M))<g(M).
$$
The first upper estimate applies for all sufficiently large $n$.
In the second, decoding first gives an ordinary passage at $D_n(M)$.
A second contraction by $1/\rho$ gives an open passage at $M$ with
volume $l_n(M)$ and a possible cubical allowance $(1-1/\rho)/2$,
using the [endpoint slides](REMOTE_MARGINS.md#the-cost-of-a-prescribed-margin).
The one-sided limit theorem now yields
$$
 \boxed{\quad l_n(M)\in\mathcal O_M,\quad
          l_n(M)\to O(M),\qquad U_n(M)\to W(M).\quad}              \tag{3}
$$
Thus $O(M)$ is lower semicomputable and $W(M)$ upper semicomputable
uniformly on positive rationals. If the two coincide, searching
until the enclosure is sufficiently narrow computes the ordinary
supremum as well. At a jump (3) alone gives no stopping rule for a
prescribed accuracy in $V(M)$.

There is a refinement inequality $B_{2n}(M)\le8B_n(M)$.
Map every selected fine cube and every rotation cell to its dyadic
parent. Material connectivity, incidence up to sign and the pole are
preserved. A selected parent needs just one of its selected children
to witness each test. The two center displacements cost at most
$4/(2n)$ together by the same rounding calculation with the
child-to-parent radii. Adding the fine tolerance gives $4/n$.
Each material parent has at most eight children. In particular,
with $b_k=B_{2^k}(M)$,
$$
       W(M)=8b_0-\sum_{k\ge0}\frac{8(8b_k-b_{k+1})}{8^{k+1}}.       \tag{4}
$$
The nonnegative terms telescope by (3). The first two levels below
give $8b_0=48$ and $8b_0-b_1=0$. The [distant series](REMOTE_GRID.md)
uses smaller tolerances and has a separate pointwise tail estimate.

## The inverse with a certified error

Fix rational $r>0$. Let $C=C(r)$ be the [critical gap](REMOTE_FRONTIER.md).
For any positive rational $M$ compare $(M+1)^3r$ with $U_n(M)$.
Equations (1) of the critical-gap proof and (2) above imply
$$
 M\le C\quad\Longrightarrow\quad (M+1)^3r\le U_n(M)
 \quad\Longrightarrow\quad (M+1)/\rho-1\le C.                     \tag{5}
$$
If the last length is positive, the decoded ordinary passage is
a relaxed witness of at least the required volume there. Otherwise
the last comparison follows from $C\ge0$.

Choose an integer $K\ge1$ with $(K+1)^3r>48$. Then $C\le K$.
Try $k/n$ for $1\le k\le nK$, also accepting zero, and let $c_n$
be the largest accepted length. By (5) and rounding $nC$ down,
$$
 \frac{c_n+1}{\rho}-1\le C\le c_n+1/n,\qquad
 |C-c_n|\le16(K+1)/n.                                             \tag{6}
$$
This proves computability of the inverse even at gaps where the
direct enclosures fail to shrink to a point. No monotonicity of the
graph tests is required. For a shorter search, start at $0,nK+1$
as the accepted and rejected indices, respectively. Bisect in
integer indices, updating the endpoint with the same test result
as the midpoint until the two indices are consecutive. These need
not locate the **last** success. They still give the two bounds in
(6) by applying (5) at the two adjacent indices. Only logarithmically
many graph evaluations are then required.

## A table for all gaps

For a uniform error, use the compact coordinate $x=M/(M+1)$. Define
a single row of rationals for each $n$,
$$
  u_0=9,\qquad u_j=\min(9,s_n(j/(n-j)))\quad(0<j<n),\qquad
  u_j=0\quad(j\ge n).
$$
The nine comes from the entrance box. For **real** $M>0$ and
$0\le i<n$ with $i/n\le x\le(i+1)/n$,
$$
 u_{i+17}<g(M)\le f(M)\le h(M)\le u_i,\qquad
 \sum_{i=0}^{n-1}(u_i-u_{i+17})\le153 .                            \tag{7}
$$
Indeed the upper bound follows from order of the normalized functions.
At $j=i+17<n$, the shifted length in (2) has coordinate
$$
 1-\rho(1-j/n)=(j-16)/n+16j/n^2 > (i+1)/n .
$$
Apply the strict comparison at this larger length. The remaining
lower bounds are zero. In the sum all but the first 17 terms cancel,
with the terms past the end of the row equal to zero.

**Consequences.** Use half-open mesh intervals to define step functions
from the two endpoints of (7). Their integrated difference is at most
$153/n$. The total length in $x$ of the cells with vertical error
larger than $\epsilon$ is at most $153/(n\epsilon)$. The integral of
any one of the three normalized functions over any rational $x$ range
is computable by summing the two rational rectangles in each cell,
clipping the last and first cells if necessary. For instance the full
integral of the ordinary rate is
$$
             \int_0^\infty \frac{V(M)}{(M+1)^5}\,dM.
$$
Over a bounded rational length range $[A,B]\subset(0,\infty)$,
the integral of $V(M)$ itself has rational upper and lower sums from
integrating the step bounds multiplied by $(1-x)^{-5}$, with error
at most $153(B+1)^5/n$. All three integrals agree by the
[countable exception theorem](REMOTE_LIMITS.md#the-two-limits).

For a target $r>0$ let $j$ be the largest index below $n$ with
$u_j\ge r$, always accepting zero. Put $p_n=j/n$. The analogous
estimate is
$$
 p_n-16/n\le x(C(r))\le p_n+1/n .                                 \tag{8}
$$
Every positive index below or at the critical coordinate passes.
For a passing positive index its shifted coordinate is at least
$p_n-16/n$, so the target is feasible there in the relaxed inequality
sense whenever that length is positive. Thus the error is uniform in
$r$. The signed limiting radius of [equation (3)](REMOTE_FRONTIER.md#prescribing-the-volume-first)
has rational approximation $((M+1)p_n-M)/2$ with error at most
$8(M+1)/n$. At fixed $M$ an error $\eta$ in
$v^{1/3}$ increases the radius error by at most $5\eta/8$ by the
[ball comparison](REMOTE_BALL.md#a-uniform-bound-for-the-inverse).
This gives an effective approximation for real input supplied with
rational error bounds. At zero the radius formula is a limiting
value. This procedure does not decide exact equality or ordinary
endpoint attainment.

## First coefficients and reproduction

The [Python implementation](poses/remote_gap.py) uses integer rotations,
rational intervals of admissible gaps, and a graph search that prefers
smaller exit-width excess. The first two resolutions admit all the
material indices. These certificates need no failure search.

| Level | Cells in walk | Lower endpoint for $M$ | Upper endpoint for $M$ |
| ---: | ---: | ---: | ---: |
| 1 | 11 | 0 | unbounded |
| 2 | 80 | 0 | $96489/31843$ |
| 2 | 146 | $128441/49755$ | $80105/11681$ |
| 2 | 159 | $238757/47211$ | unbounded |

Intersect each interval with $M>0$. These cover all positive gaps at
each level, so $B_1(M)=6$ and $B_2(M)=48$. The middle walks can use
both wings at once. The [tests](poses/test_remote_gap.py) check the
intervals, compare the linear scan with literal four-index tests, and
independently check entire motions decoded from two examples. On a
leg only the quaternion or the translation varies. After multiplication
by the positive squared quaternion norm the wall tests have degree
at most two in time and are affine in the material coordinates. Bounds
on all three Bernstein coefficients over each cube suffice on the
entire leg. This last test is only a sufficient certificate.

From the repository root run

```sh
u=results/orourke-3d-sofa/upper
python3 -B "$u/poses/remote_gap.py"
python3 -B -m unittest discover -s "$u/poses" -p 'test_remote_gap.py'
python3 -B "$u/verify_exposure.py"
```

The direct reference search has $2^{6n^3}$ selections and $O(n^3)$
rotation cells per selection. The [26-direction height code](REMOTE_HEIGHTS.md)
also applies here. For each accepted cell fix a translation witnessing
(1). Every clause pulled back through that pose is a half-space or a
disjunction of two half-spaces with orthogonal normals. The same holds
for each endpoint. Enlarging the selection to its discrete cone hull
within the index box preserves **each** witness. Its 26-connected
component containing the original selection therefore passes. At a
maximum that component cannot be larger. Enumerating height codes and
components as in the distant problem suffices, giving $2^{O(n^2)}$
times a polynomial in the input bit length and $n$, in polynomial
space. This is a written reduction. The Python and Lean definitions
use direct finite enumeration.

## Lean proof map

| Claim | File |
| --- | --- |
| Universal box and choice of frame | [RemoteUniversalBox](RemoteUniversalBox.lean) |
| Perturbation, effective gap and rescaling | [RemotePadded](RemotePadded.lean) |
| Encoding and interpolation through cells | [RemoteAnyGrid](RemoteAnyGrid.lean) |
| Removing translations | [RemoteWallTests](RemoteWallTests.lean) |
| Antipodal incidence, rational wall predicates | [RemoteSignedCells](RemoteSignedCells.lean), [RemoteRationalCells](RemoteRationalCells.lean) |
| Executable finite coefficient and (2) | [RemoteGapCount](RemoteGapCount.lean) |
| Attainable open witnesses and the two limits (3) | [RemoteOneSided](RemoteOneSided.lean) |
| Refinement and the nonnegative series (4) | [RemoteGapRefinement](RemoteGapRefinement.lean) |
| Finite inverse on a bounded search range, (5) and (6) | [RemoteInverse](RemoteInverse.lean) |
| Full-axis brackets and finite sum (7) | [RemoteRateTable](RemoteRateTable.lean) |
| Uniform inverse and radius estimates (8) | [RemoteLookup](RemoteLookup.lean) |

Lean uses both signs of the quaternion cells. Duplicated indices for
the fixed coordinate have identical tests and incidence. The Python
implementation collapses them and uses a representative with positive
fixed entry. The explicit small coefficients, bisection variant and
integral corollaries are outside the Lean proofs.

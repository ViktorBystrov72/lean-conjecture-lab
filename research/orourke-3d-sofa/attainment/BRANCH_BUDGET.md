# The exact limit of the transfer counts

Use a fixed branch of [dyadic selections](../../../results/orourke-3d-sofa/upper/REMOTE_LIMIT.md)
and its limiting body $B$ in entry coordinates. At level $n=2^k$ let
$\tau_n$ be the minimum number of label changes along an accepted walk
for that selection. Count each changing edge once, including changes
between different touching cells. A repeated vertex is allowed.

Let $\tau(B)$ be the least $r$ for which there are $r+1$ nonempty
compact connected sets of rotations with the following properties.

* Their labels alternate, starting with the lower and ending with
  the upper label. Every rotation in a set passes its label on $B$.
* The first set contains the identity. The last contains a rotation
  whose height span on $B$ is at most one.
* Consecutive sets intersect.

Put $\tau(B)=\infty$ if no such chain exists. A singleton is allowed.
The two sets meeting at a change can use different placements in the
corridor since both widths are full at the common rotation.

**Theorem.** Along every branch,
$$
                \tau_n\ \uparrow\ \tau(B).
$$
This equality concerns connected sets. The corresponding minimum for
paths can be larger. If all components of both labels are path connected
then a finite limit suffices for ordinary attainment on this branch.

There is also an unconditional [growth restriction](../../../results/orourke-3d-sofa/upper/REMOTE_BUDGET.md):
$\sum_{k\ge0} 2^{-3k/2}\tau_{2^k}<\infty$, including when $\tau(B)=\infty$.
Indeed the argument gives the bound on all outer covers of $B$.
Restrict the outer-cover walks to the selection on the branch, since
each selected cube meets $B$ and removing sites preserves the tests.

## Proof

Under the [parent map](../../../results/orourke-3d-sofa/upper/REMOTE_GRID.md#refinement-the-series-and-equality)
each accepted vertex stays accepted with its label and touching cells
map to touching cells. Both marks are preserved. Project a fine walk,
allowing repetitions. Every pair of consecutive labels is unchanged,
so $\tau_n\le\tau_{2n}$. [BranchBudget.lean](BranchBudget.lean)
checks the combinatorial step for a map preserving adjacency and labels.

Suppose first there is a chain for $B$ with $r$ changes. At a fixed
level take all rotation cells whose images meet one member of the chain.
Their intersection graph is connected by the finite closed cover
argument. Every selected material cube meets $B$, so the
[uniform rounding estimate](../../../results/orourke-3d-sofa/upper/REMOTE_GRID.md)
makes these vertices legal with the given label. Use the same cell
for each common rotation in successive lists. Join the marks and these
chosen cells inside their respective lists, changing label at each
common cell. This gives $\tau_n\le r$ at every level. For this
direction the graph test with a change at the same cell suffices.

Conversely, let the nondecreasing integers $\tau_n$ have finite limit
$r$. Choose optimal walks on a tail where $\tau_n=r$. In each of their
$r+1$ runs form the union of the rotation images of the visited closed
cells. This is a compact connected set since successive cells touch and
each cell has a connected image. Adjacent unions intersect even if the
changing edge uses two distinct cells. Take a common subsequence with
Hausdorff limits of all $r+1$ unions and ordinary limits of the terminal
rotations. Compactness of $SO(3)$ gives such a subsequence. The limits
are nonempty and connected, retain the two marks and intersect in
successive pairs. For each intersection take a subsequential limit
of points of the finite intersections.

Every point of $B$ belongs to a selected material cube at every level.
The rotation center error is $O(1/n)$ uniformly on a cell, and the
cube center errors are $O(1/n)$. Hence all the pair and triple tests
of a run hold throughout its union on $B$ at width $1+O(1/n)$. The
same holds for the terminal height test at its chosen center. Closedness
of each inequality and of the disjunction gives the exact tests in
the limit. The limiting sets form the required chain. This proves
the equality, including the case of infinite limit.

The lower bound proof works on any subsequence of levels and does not
require that the walks project to one another. In particular, requiring
all changes at same-cell switches gives the same limiting minimum,
with $\infty$ for a missing finite walk. The upper bound construction
uses only such switches and the lower bound applies to either type.

## Minimizing over bodies

Let $m_n$ minimize transfers over all selections satisfying
$|S|\ge A_n-72n^2$ and all their accepted walks. Here the choices at
different levels need not be related. Then
$$
   \lim_{n\to\infty} m_n = \min_B \tau(B),
$$
where $B$ ranges over normalized relaxed maximizers. For the upper
bound take the outer covers of any such $B$ at every level. They meet
the size bound and the same chain argument applies. For the lower
bound, if the lower limit is finite, choose a subsequence with constant
minimum equal to that lower limit. The material unions have a common
Hausdorff limit along a further subsequence. It is compact and connected,
and has volume at least $V$ by upper semicontinuity of volume on compact
sets and the size bound. The run argument above applies since every
limit point of the material can be approximated along this subsequence.
Apply the finite closed cover argument to this chain at every dyadic
level, now taking all material cubes meeting the limit. This gives
relaxed feasibility by the [rotation criterion](../../../results/orourke-3d-sofa/upper/REMOTE_LIMIT.md#where-the-path-question-enters).
Its volume is therefore exactly $V$. If the lower limit is infinite
the upper bound rules out any finite chain. The equality in the finite
case forces the integer $m_n$ to be eventually constant.

## What the limit leaves open

A connected member of the chain need not supply a path between two
prescribed points. A finite transfer count resolves just the issue of
infinitely many changes of label. For an ordinary passage the
[block criterion](../../../results/orourke-3d-sofa/upper/REMOTE_ATTAINMENT.md)
also controls oscillations within runs. A sufficient stronger bound is
the [uniform length bound](ROTATION_BUDGET.md). The existence of an
appropriate branch at volume $V$ is open here.

## Finite examples

[The level-two computation](TWO_TURNS.md) tests a maximizing selection
at one level. The [double-screw estimates](ROTATION_BUDGET.md) apply to
a particular body strictly below the volume bound. Neither gives a
uniform transfer bound for near-maximizers as $n$ grows.

### Exact traversal of the double-screw rotation cells

From this directory run

```sh
knots=../../../results/orourke-3d-sofa/variational/double-screw-rational-knots.txt
python3 -B block_budget.py "$knots"
```

[The traversal](tunnel_budget.py) splits each affine quaternion
segment at equalities of absolute coordinates. On each piece the
leading coordinate and its sign are fixed, with the first index
chosen for persistent ties. Each scaled free coordinate is a ratio
of affine functions with fixed denominator sign, hence monotone.
Grid faces at even integers have rational crossing times. For each
remaining open piece the midpoint selects a closed cell, and both
ends are checked in that cell. Closure of the whole piece also
follows directly by linear interpolation before radial projection,
since the cone over a cell is convex. Retain the canonical cells
at the knots and both endpoint poses. Merge consecutive equal cells
only within a label. Knot 3600 is present twice with different
labels. Every consecutive cell pair passes the integer adjacency
test. Wall feasibility relies on the original slab certificate and
the uniform rounding estimate, not sampling at the knots alone.

[The block counter](block_budget.py) uses rational matrix entries
and the range of each of the nine coordinates of a block. Greedily
taking the longest admissible prefix is optimal since any suffix of
an admissible block is admissible. The displayed length is rounded,
with each step enclosed between multiples of $10^{-18}$ before
summation. The exact rational upper bound is used for the budget
check. The vertex counts include the two copies of the switch cell.

| $n$ | Vertices | Transfers | Center length | $b_1$ | $b_2$ | $b_3$ | $b_4$ | $b_6$ | $b_8$ | $b_{10}$ | $b_{12}$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 2270 | 1 | 13.572043524 | 8 | 14 | 26 | 50 | 200 | 1286 | 2270 | 2270 |
| 8 | 3258 | 1 | 9.694076578 | 8 | 14 | 26 | 50 | 201 | 1397 | 3258 | 3258 |
| 16 | 5236 | 1 | 7.759978880 | 8 | 14 | 26 | 50 | 198 | 795 | 3943 | 5236 |
| 32 | 9194 | 1 | 6.795023386 | 8 | 14 | 26 | 52 | 200 | 808 | 4384 | 9194 |
| 64 | 17110 | 1 | 6.312648125 | 8 | 14 | 26 | 52 | 201 | 790 | 3175 | 14573 |

These counts describe one choice of lists. They imply no
asymptotic length bound for arbitrary grid walks.

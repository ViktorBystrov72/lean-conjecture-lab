# Lean proof of the exact series in the physical corridor

For the combined statement see [Distant.lean](../../../ConjectureLab/Orourke/Distant.lean),
`OrourkeSofa.Remote.Distant.distant_turns`. It includes both exact
representations, the physical least upper bound, the convergence of the
ordinary constructions, open and relaxed volumes and the criterion for
attainment. [Run all extensions together](#reproduce-the-proof).

The ten core statements are in [RemoteSeries.lean](../../../ConjectureLab/Orourke/RemoteSeries.lean),
namespace `OrourkeSofa.Remote.Discrete`. Their inputs are the clear
length $M\ge6$ and, for finite bounds, a positive natural number $n$.
The coefficient `coefficient n` is a natural number computed from $n$
alone by [finite integer tests](../../../ConjectureLab/Orourke/RemoteIntegers.lean). The
[mathematical description](REMOTE_GRID.md) gives a smaller equivalent
graph and an explicit procedure for reading off the moving solids.

Let $A_n$ be that coefficient and put
$T_k=(8A_{2^k}-A_{2^{k+1}})/8^{k+1}$. In particular the sequence
`summand` starts at index zero. The main result is
$$
\operatorname{IsLUB}\!\left(\mathcal V_M,\; 6-\sum_{k=0}^\infty T_k\right),
\qquad
\mathcal V_M=\{|B|\mid B\text{ compact, connected, with a passage in } K_M\}.
$$
`integer_lub` means that the displayed real number is an upper bound
and is below every other upper bound. The existence of a passage of
exactly this volume [remains open](REMOTE_ATTAINMENT.md).

## Scope of the final statements

| Lean theorem | Conclusion |
| --- | --- |
| `base_count` | $A_1=6$, by two rotation arcs |
| `integer_refinement` | $A_{2n}\le8A_n$, so natural-number subtraction loses nothing |
| `integer_enclosure` | $A_n/(n+4)^3\le\sup\mathcal V_M\le A_n/n^3$, with gap at most $72/n$ |
| `integer_witness` | An accepted selection gives a compact connected solid of the lower volume with a strong passage for every $M\ge6$ |
| `integer_upper` | Every passing body has volume at most the series value |
| `integer_sequence` | A single sequence of passing bodies works simultaneously at all these lengths and its volumes tend to the series value |
| `integer_series` | The series converges and gives both weak and strong exit suprema |
| `integer_lub` | The series value is the least upper bound of the physical volumes |
| `certified_error` | After $k$ terms both the remaining excess and the constructed volume shortfall are at most $72/2^k$ |
| `integer_equality` | For any given passing body, missing at most $72n^2$ sites relative to $A_n$ at every scale is necessary and sufficient for equality |

The claims are about an exact convergent representation with an
effective remainder. The Lean computation of `coefficient` enumerates
all selections, with deliberately simple finite reachability. It is
unsuitable for direct high-precision evaluation. The reduced
[height-word formula](REMOTE_HEIGHTS.md), the [second-level cut](poses/remote_grid_second.cpp)
giving $A_2=44$, the [numerical bounds](../README.md#numerical-bounds) and
the [attainment criterion for families of walks](REMOTE_ATTAINMENT.md)
are separate results. None is used as a premise of the ten theorems.

## What counts as a motion

[RemotePhysical.lean](../../../ConjectureLab/Orourke/RemotePhysical.lean) defines the three closed arms
in ordinary real coordinates. The entrance has $x\le0$ and
$0\le y,z\le1$. The middle arm has $0\le x,z\le1$ and $0\le y\le M+2$.
The exit has $0\le x\le1$, $M+1\le y\le M+2$ and $z\ge0$. The portion
of the middle arm with $y\ge M+1$ is contained in the exit. Thus the
union agrees with the [three arms in the question](../SOURCES.md#the-question-and-the-corridor)
and is exactly the pointwise predicate `Translation.Fits`. A weak exit has
the body in the exit arm. A strong exit additionally requires $z\ge1$.

A pose consists of a matrix in Mathlib's `specialOrthogonalGroup (Fin 3) ℝ`
and a translation vector. The pose acts by matrix-vector multiplication
and addition. `JoinedIn (legal M B) g h` gives a continuous path on
the closed unit interval. Every point of the body must satisfy the
wall predicate for every pose of this path. Neither end rotation is
prescribed. `vol` uses three-dimensional Lebesgue measure. Compactness
ensures finiteness. `IsConnected` includes nonemptiness.

[RemoteRotated.lean](../../../ConjectureLab/Orourke/RemoteRotated.lean) handles arbitrary initial
rotations by replacing $B$ by $R_0 B$ and $R$ by $RR_0^T$. The determinant
formula for Lebesgue measure proves volume preservation. The final unit
slide also proves equivalence of weak and strong exits for each body.
[RemoteSO3.lean](../../../ConjectureLab/Orourke/RemoteSO3.lean), [RemoteCharts.lean](../../../ConjectureLab/Orourke/RemoteCharts.lean)
and [RemoteSigns.lean](../../../ConjectureLab/Orourke/RemoteSigns.lean) verify the quaternion formula,
four inverse charts and the sign choices. To see why a global section is
unnecessary, take an allowed matrix path and mark the times reachable
by a signed pose path from the initial representative. On a connected
path piece contained in one chart, either sign lifts continuously and
one agrees with the representative at a marked time. Reachability
therefore propagates in both directions. The parameter interval is
locally path connected, so the marked set and its complement are open.
[RemoteLift.lean](../../../ConjectureLab/Orourke/RemoteLift.lean) proves propagation to the endpoint.

## Geometry and finite computation

* [RemoteCritical.lean](../../../ConjectureLab/Orourke/RemoteCritical.lean), [RemoteChord.lean](../../../ConjectureLab/Orourke/RemoteChord.lean)
  and [RemoteDiameter.lean](../../../ConjectureLab/Orourke/RemoteDiameter.lean) prove the diameter bound
  $\sqrt{33}$. [RemoteLength.lean](../../../ConjectureLab/Orourke/RemoteLength.lean) moves between any
  two lengths at least six while preserving every rotation.
  [RemoteOrigin.lean](../../../ConjectureLab/Orourke/RemoteOrigin.lean) handles the material translation
  into the entrance box.
* The representative length in [RemoteSpace.lean](../../../ConjectureLab/Orourke/RemoteSpace.lean) is
  seven. The entire entrance box has diameter $\sqrt{38}<7$, even before
  testing a candidate. [RemotePassage.lean](../../../ConjectureLab/Orourke/RemotePassage.lean) proves
  the wall tests, the two lifts and the possible joins at a fixed rotation.
  [RemoteRounding.lean](../../../ConjectureLab/Orourke/RemoteRounding.lean) proves the transfer estimate.
* [RemoteCells.lean](../../../ConjectureLab/Orourke/RemoteCells.lean) obtains both finite walks by closed
  covers. [RemoteDecode.lean](../../../ConjectureLab/Orourke/RemoteDecode.lean) reverses this construction
  on whole cubes. [RemoteVolume.lean](../../../ConjectureLab/Orourke/RemoteVolume.lean) uses half-open
  representatives for measure alone. It preserves every boundary point
  in the connectivity and motion arguments.
* [RemoteMaterial.lean](../../../ConjectureLab/Orourke/RemoteMaterial.lean) and [RemoteFacets.lean](../../../ConjectureLab/Orourke/RemoteFacets.lean)
  construct the actual grids. [RemoteRefinement.lean](../../../ConjectureLab/Orourke/RemoteRefinement.lean)
  projects a walk and counts the children. [RemoteFirst.lean](../../../ConjectureLab/Orourke/RemoteFirst.lean)
  proves the base coefficient. [RemoteExact.lean](../../../ConjectureLab/Orourke/RemoteExact.lean) and
  [RemoteEquality.lean](../../../ConjectureLab/Orourke/RemoteEquality.lean) give convergence and the
  fixed-body equality criterion. [RemoteResult.lean](../../../ConjectureLab/Orourke/RemoteResult.lean)
  puts these results back into the physical pose model.
* [RemoteFinite.lean](../../../ConjectureLab/Orourke/RemoteFinite.lean) proves finite reachability by
  iteratively adding all neighbors. Each nonstationary step increases
  cardinality. [RemoteIncidence.lean](../../../ConjectureLab/Orourke/RemoteIncidence.lean) proves
  every closed intersection test. [RemoteGates.lean](../../../ConjectureLab/Orourke/RemoteGates.lean)
  proves that multiplication by $n\|q\|^2$ changes each center comparison
  into its integer version. [RemoteCount.lean](../../../ConjectureLab/Orourke/RemoteCount.lean) proves
  that the executable search and the geometric count agree at all levels.

### Signed and antipodal cells

The formal search uses all eight facets and literal intersections.
Each index stores four subdivision slots. The slot on the fixed axis
is ignored, so these copies have identical tests and adjacencies.
Forgetting this slot and identifying opposite facets takes a signed
walk to the smaller graph in [the integer series](REMOTE_GRID.md).
Conversely choose the sign of the initial cell to contain the positive
pole. At each subsequent junction choose the sign so the next cell
intersects the current signed one. The integer matrix and its denominator
are quadratic and unchanged by sign. The unused slots may be arbitrary.
Thus the two definitions give the same accepted sets and counts. The
formal theorem uses the signed definition directly.

## Reproduce the proof

Run these commands from a clone of the repository with [Elan](https://lean-lang.org/install/)
and Python 3.9 or later. The project pins Lean and Mathlib to 4.36.0.
The first command fetches compiled Mathlib dependencies on a fresh checkout.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true results/orourke-3d-sofa/Audit.lean
lake env leanchecker ConjectureLab.Orourke.Distant
python3 results/orourke-3d-sofa/verify.py --all-checkers
```

The [audit](../Audit.lean) requests axiom reports for 219 named declarations
in the 56 modules. The [replay script](../verify.py) builds the final module,
checks each name and rejects any axiom outside `propext`, `Classical.choice`
and `Quot.sound`. It then exports those declarations and their transitive
dependencies with `leanexport` and runs `leanchecker --from-export`.
The direct module check above replays only the final module against its
imports. The export check starts with an empty environment.

With `--all-checkers` the script passes the same file to `leanchecker`,
`leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche` and `con-ron`.
The two `leanchecker` modes use Lean's kernel. Use `--output NEW_DIRECTORY`
to keep the export. The default uses a temporary directory.
These programs check one formal argument. The computations behind the
[numerical bounds](../README.md#numerical-bounds) are separate.

## The limit and the relaxed maximum

Eight modules extend the core proof to the limit body and the relaxed maximum.
The [mathematical note](REMOTE_LIMIT.md) describes the single body
and distinguishes a compact connected set of poses from a continuous
path. The additional statements are in `OrourkeSofa.Remote.Limit`.

| Module | Verified conclusions |
| --- | --- |
| [RemoteNested](../../../ConjectureLab/Orourke/RemoteNested.lean) | Compatible selections exist. Their intersection has volume $V$, is compact and connected, and lies within maximum-coordinate distance $1/n$ of each point of the outer union at level $n$. |
| [RemoteHomothety](../../../ConjectureLab/Orourke/RemoteHomothety.lean) | A continuous motion of a smaller copy at unchanged corridor length, one exact-volume shape for all strict contractions, and $[0,V)\subseteq\mathcal V_M\subseteq[0,V]$. |
| [RemoteTrace](../../../ConjectureLab/Orourke/RemoteTrace.lean) | For fixed entrance coordinates in the box, a connected rotation and phase trace exists exactly when every dyadic occupied set passes, or equivalently every positive strict contraction passes with that entrance orientation. |
| [RemoteContinuum](../../../ConjectureLab/Orourke/RemoteContinuum.lean) | The path version of the trace criterion and a physical continuum for the single body at every $M\ge6$. |
| [RemoteLabelPaths](../../../ConjectureLab/Orourke/RemoteLabelPaths.lean) | Separation by clopen sets in a compact space. Its separate finite joining theorem is used in the [contact analysis](REMOTE_CONTACTS.md). |
| [RemoteCompactLift](../../../ConjectureLab/Orourke/RemoteCompactLift.lean) | For a connected physical trace a component of its full signed lift from a chosen entrance representative reaches an exit representative. |
| [RemoteRelaxed](../../../ConjectureLab/Orourke/RemoteRelaxed.lean) | With free end orientations and arbitrary compact connected material, the relaxed volumes are exactly $[0,V]$. The upper endpoint is a maximum for compact connected sets of poses. |
| [RemoteMaxima](../../../ConjectureLab/Orourke/RemoteMaxima.lean) | The infinite branches of a tree defined by finite integer tests yield exactly the normalized relaxed maximizers. Ordinary attainment is equivalent to a path for at least one such branch. |

In `physicalContinuum`, `Spans (legal M B) g t` means there exists
a compact connected subset of the legal matrix poses containing $g,t$.
The `path_iff` statement uses `JoinedIn` and imposes a continuous time
parameter. The proof never replaces `Spans` by `JoinedIn` at scale one.

## Arithmetic and clearance

[RemoteArithmetic.lean](../../../ConjectureLab/Orourke/RemoteArithmetic.lean) proves the finite-sum
formula for the complete site family, signed digit range, convergence,
physical least upper bound and truncation error. The
[arithmetic guide](REMOTE_DIGITS.md) explains the two grids for
computing one digit.

The [clearance analysis](REMOTE_CLEARANCE.md) has four formal parts.

| Module | Verified conclusions |
| --- | --- |
| [RemoteClearance](../../../ConjectureLab/Orourke/RemoteClearance.lean) | The exact protected corridor and both endpoint slides. At radius $r$ the volume set is scaled by $(1-2r)^3$. |
| [RemoteWallContact](../../../ConjectureLab/Orourke/RemoteWallContact.lean) | At the original weak endpoint convention, volumes of passages wholly inside the open corridor form $[0,V)$. Every attaining path meets the physical boundary. |
| [RemoteOpposition](../../../ConjectureLab/Orourke/RemoteOpposition.lean) | A continuous translation changes any strong passage with a lower bound $2r$ on each opposite sum into an $r$-protected passage. The classes agree. |
| [RemoteWallPair](../../../ConjectureLab/Orourke/RemoteWallPair.lean) | The sharp bound in terms of the minimum opposite sum, simultaneous contacts, the four possible face pairs, and the additional weak-exit case. |

## Combined verification

[Distant.lean](../../../ConjectureLab/Orourke/Distant.lean) imports the three extensions
together. In addition to `distant_turns`, `profile` and `profile_lub`
give the [critical clearance of a copy](REMOTE_CLEARANCE.md#a-sharp-threshold-for-every-limiting-shape)
on each branch. The theorems `one_critical_copy` and `all_critical_copies`
relate attainment of this clearance to ordinary attainment of $V$.

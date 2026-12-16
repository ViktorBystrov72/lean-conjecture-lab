# Lean entry points for the positive expansion and the run algorithms

The [positive expansion](sparse-positive-runs.md) bounds the length of a shortcut segment in terms of its run count. The [application to clocks and closed walks](sparse-run-search.md) gives an exact decoder with a run budget and a finite search with a valley budget. The single aggregate import is [CollatzSparsePositive](../../ConjectureLab/CollatzSparsePositive.lean).

~~~lean
import ConjectureLab.CollatzSparsePositive
open ConjectureLab.Collatz.Sparse.HeightGrid

#check Positive.firstTime_iff
#check Positive.probe_iff
#check RationalIntervalTheorem.run_time
#check RationalIntervalTheorem.run_cycle_growth
#check RationalIntervalTheorem.run_budget
#check RationalIntervalTheorem.run_exclusion
~~~

## Mathematical inputs

The main estimates take `ef : RationalIntervalTheorem`. This is the rational three-place case of J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), *Annals of Mathematics* **177** (2013), 513–590, [Theorem 1.2](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4) and [Lemma 15.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=55). The [height argument](sparse-height-roots.md) gives the proved chain to `ef.intervals.input : IntervalInput`. This is the only external premise in the passage to the interval count. The published theorem itself has no Lean proof in these files. The [two-logarithm estimate](../../ConjectureLab/LogTwoThreeCertificate.lean) used for the minimum of a closed walk has a kernel proof.

The elementary evaluator and its correctness can also be imported separately.

~~~lean
import ConjectureLab.CollatzSparsePositiveClock
open ConjectureLab.Collatz.Sparse.HeightGrid

#check Positive.decode
#check Positive.decode_iff
#check Positive.decode_none
#check Positive.firstTime
#check Positive.eventually_firstTime
~~~

## Counts and clocks

* `Positive.runs x t` is zero for the empty input word. For $t>0$ it counts $0\to1$ edges among the first $t$ inputs plus one if the source is odd.
* `Positive.count x t` is the number of pairs of a run of ones and a run of zeros. For $t>0$ it is one plus the internal $0\to1$ edge count, including an initial zero run when needed.
* `ABC.valleys t x` counts $0\to1$ edges including the edge to the endpoint. On a closed walk this is invariant under rotation. At a minimum it equals `Positive.count x t`.
* `PrefixRuns.count t x` counts $1\to0$ edges including the edge to the endpoint. On a first-visit word it equals `Positive.runs x t` by `Positive.clock_runs`.
* `Delays.Clock x t d` records the first shortcut visit and the odd count. The ordinary elapsed time is $t+d$. `Delays.Arrival x D` records the ordinary first visit.

## Statements with no interval hypothesis

The entries in this table are in `ConjectureLab.Collatz.Sparse.HeightGrid.Positive`.

| Name | Statement |
| --- | --- |
| `jump_spec` and `jump_of_block` | At an odd input greater than 1, the binary arithmetic jump is the unique full pair with odd endpoint. |
| `decode_iff` and `decode_none` | Success is equivalent to a first visit with the reported clocks and at most the given number of runs. Failure excludes exactly those visits. |
| `firstTime_iff` and `firstTime_arrival` | The returned sum is precisely the ordinary first-visit time under the run bound. |
| `eventually_firstTime` | A positive input has ordinary first visit at time $D$ if and only if some budget returns $D$. |
| `Visit.resume`, `Visit.through` and `decode_at` | Actual calls of the arithmetic loop and its stopping alternatives. |
| `rotated`, `Minimum.pairs` and `Minimum.small` | Rotation to a minimum preserves the valley count, realizes it as a pair count and gives $z<16p^{16}$. |
| `probe_iff` | An accepted candidate is exactly a minimum greater than 1 with a return using the given valley budget. |
| `findCycle_hit` and `findCycle_sound` | Any result of the finite search supplies an actual nontrivial return. |

## Statements with the explicit interval hypothesis

For `ef : RationalIntervalTheorem` in `ConjectureLab.Collatz.Sparse.HeightGrid` the methods below are available. Short returns are allowed. Write $A=\log_2(7/4)$, $\beta=\log_2(440)$ and $G(m)=2^{100}m^{18}440^m$.

| Method | Output |
| --- | --- |
| `ef.run_scales` | A common set of at most $2^{88}m^{17}440^m$ exceptional dyadic scales, with no lower length cutoff. |
| `ef.run_time` | The forward length inequality with $12+\lceil k/m\rceil A+G(m)$. |
| `ef.run_near` | The return inequality with $15+(\lceil k/m\rceil+1)A+G(m)$ when the separation test fails. |
| `ef.run_cyclic` | The return inequality on closed walks using the exact cyclic valley count and the forward right-hand side. |
| `ef.run_rate` and `ef.run_inverse` | Finite-argument bounds with leading coefficient $\beta A$. For both directions of either bound use `Positive.Bound.rate` and `Positive.Bound.inverse`. |
| `ef.run_cycle_growth` | A lower bound $c\log_2 p\,\log_2\log_2 p$ for the valley count, for $c<1/(\beta A)$ above the specified threshold. |
| `ef.run_record_growth` and `ef.run_prefix_growth` | The corresponding bounds for the run count of a record return and of a fixed-start prefix. |
| `ef.run_first` and `ef.run_first_growth` | Ordinary first-visit time and the lower bound on the number of runs for a long first visit. |
| `ef.run_budget` | Uniform integer bounds on the odd count, shortcut time and every intermediate state. |
| `ef.run_sizes` | Bounds on current values, clocks and the next arithmetic product at the actual calls, including rejected inputs. |
| `ef.run_prefix_time` | The leading-bit panel, using the reduced odd cap and the usual separation and run promises. |
| `ef.run_period` | An explicit bound on the period and on a vertex of any positive closed walk under a valley bound. |
| `ef.run_candidates` and `ef.run_exclusion` | Completeness of the finite candidate range and equivalence of an unsuccessful search to nonexistence within the valley budget. |

For the other panel statements use `Positive.panel ef.intervals.input` and `Positive.panel_odd ef.intervals.input`. The search size theorem is `Positive.probe_sizes ef.intervals.input`. The estimate on the arithmetic exponent is `Positive.exponent_rate`, with the eventual form `Positive.exponent_eventual`. The bit-complexity analysis and the enumeration cost for auxiliary tail lists are paper arguments.

## Modules in dependency order

All files below have prefix `ConjectureLab/CollatzSparsePositive` and suffix `.lean`. The paths module depends on [CollatzSparseHeight](../../ConjectureLab/CollatzSparseHeight.lean) and [CollatzABCValleys](../../ConjectureLab/CollatzABCValleys.lean). The jump and budget modules also use [CollatzPrefixWord](../../ConjectureLab/CollatzPrefixWord.lean).

| Suffix | Contents |
| --- | --- |
| Paths | True parity words, pair counts, splits and minima. |
| Expansion | Positive coordinates, telescoping and both prime divisibilities. |
| Grid | Rounding grids and the cyclic shift in the even counts. |
| Local | The three local inequalities. |
| Counts | The catalog estimate and the common exceptional set. |
| Groups | The length estimate with a single elapsed variable through the cut. |
| Bounds | Pointwise logarithmic estimates. |
| Rate | Finite-argument bounds retaining the base 440. |
| Growth | Effective leading terms for the run count. |
| Budget | An integer exponent and a cap on the odd clock. |
| Panel | Leading-bit answers with the reduced cap. |
| Jump | Trailing zeros, binary powering and the arithmetic jump. |
| Clock | Full-input evaluator and its specification. |
| Size | Arbitrary prefix bounds. |
| Trace | Operand sizes at calls of the arithmetic decoder. |
| Cycles | Rotation, cyclic estimates and the period cutoff. |
| Return | Criterion for an individual candidate minimum. |
| Search | Finite search, soundness, completeness and operand sizes. |
| Empty suffix | Main consequences directly from the rational interval theorem. |

## Kernel checks

The [combined audit](Audit.lean) includes the dependency checks. A selection is

~~~lean
#print axioms Positive.Path.expand
#print axioms Positive.Table.nondeg
#print axioms Positive.Table.sum_two
#print axioms Positive.Table.three
#print axioms Positive.Table.two
#print axioms Positive.prior_sum
#print axioms Positive.Table.small
#print axioms Positive.exceptional
#print axioms Positive.Bound.actual
#print axioms Positive.exponent_rate
#print axioms Positive.decode_iff
#print axioms Positive.decode_none
#print axioms Positive.probe_iff
#print axioms Positive.findCycle_sound
#print axioms Positive.probe_sizes
#print axioms RationalIntervalTheorem.run_cycle_growth
#print axioms RationalIntervalTheorem.run_prefix_time
#print axioms RationalIntervalTheorem.run_exclusion
~~~

With Lean 4.36.0 all 79 declarations in the control list reported subsets of `propext`, `Classical.choice` and `Quot.sound`. All six signature checks succeeded. Kernel dependency reports for implications leave the hypotheses in their types intact.

# Lean guide to coordinate partitions and the two interval inputs

The entry module is [ConjectureLab.CollatzSparseFrame](../../ConjectureLab/CollatzSparseFrame.lean). The corresponding proof is in [Coordinate partitions and the distinguished subspace in three places](sparse-frame-partitions.md). The trajectory consequences use the earlier [scale modules](sparse-scale-roots.md).

## What the hypotheses mean

* `Maximizer` uses the ratio of the minimum basis weight to the codimension in the original rational coordinates. `RowBasis` requires the right number of rows and the vanishing test on their common kernel. This is the square linear map criterion for a basis of the dual.
* `CanonicalIntervals` is the rational interval conclusion of [Evertse and Ferretti, Theorem 2.3 and (2.21)](https://doi.org/10.4007/annals.2013.177.2.4) with the specified coordinate systems and $R=2n$. It is an explicit proposition used as a theorem argument. Existence and uniqueness of the rational optimizer, its disjoint equations, a unit maximal minor and the Gram determinant bounds are proved in the imported modules.
* `NoBatch` is an explicit additional input from Sections 2.2–6 of [the varying-systems manuscript](polynomial-intervals.md). It excludes a separated tuple of semistable integer points. Its statement allows different systems and dimensions at different parameters. It has no assumption about computing or locating a last exceptional interval. The manuscript is a research argument pending independent review.
* `SemistableIntervalTheorem` is the index-count consequence of `NoBatch`. It suffices for the trajectory estimates. The fixed-system premise by itself supplies no simultaneous bound of this kind.

The entry module uses the project toolchain. After building it, one can make a separate Lean file containing the following controls.

```lean
module

import ConjectureLab.CollatzSparseFrame

open ConjectureLab.Collatz.Sparse.HeightGrid.Frames

#print RowBasis
#print Maximizer
#print CanonicalIntervals
#print InstanceAt
#print NoBatch
#print SemistableIntervalTheorem

#check criterion
#check quotient
#check supermodular
#check optimizer
#check Maximizer.disjoint
#check Maximizer.outside
#check partition_maximum
#check CanonicalIntervals.specialize
#check CanonicalIntervals.cycle
#check CanonicalIntervals.first
#check CanonicalIntervals.exclusion
#check point
#check NoBatch.intervals
#check NoBatch.cover
#check NoBatch.cycle
#check NoBatch.first
#check NoBatch.prefix_growth
#check NoBatch.exclusion

#print axioms criterion
#print axioms quotient
#print axioms supermodular
#print axioms Distinguished.unique
#print axioms Distinguished.fibers
#print axioms Matches.scores
#print axioms optimizer
#print axioms Maximizer.disjoint
#print axioms Maximizer.outside
#print axioms partition_maximum
#print axioms CanonicalIntervals.specialize
#print axioms CanonicalIntervals.cycle
#print axioms CanonicalIntervals.first
#print axioms CanonicalIntervals.budget
#print axioms CanonicalIntervals.exclusion
#print axioms Tiny.reduce
#print axioms no_line
#print axioms Tiny.distinct
#print axioms collapse
#print axioms point
#print axioms strips
#print axioms NoBatch.intervals
#print axioms SemistableIntervalTheorem.cover
#print axioms NoBatch.cover
#print axioms NoBatch.cycle
#print axioms NoBatch.close
#print axioms NoBatch.record
#print axioms NoBatch.first
#print axioms NoBatch.prefix_growth
#print axioms NoBatch.size_bound
#print axioms NoBatch.budget
#print axioms NoBatch.exclusion
```

Read the theorem types alongside the axiom reports. The arguments `CanonicalIntervals` and `NoBatch` remain visible in the types, including when the axiom list contains only Lean's standard foundations. Neither external theorem is registered as an axiom. Neither is proved in full by these modules.

## Dependency guide

All module names below have prefix `ConjectureLab.CollatzSparseFrame`. The order of the groups is compatible with their imports.

| Modules | Main statements |
| --- | --- |
| [Flags](../../ConjectureLab/CollatzSparseFrameFlags.lean), [Dual](../../ConjectureLab/CollatzSparseFrameDual.lean) | `flag`, `partition`. The relation space has a partition with freely chosen transversals. |
| [Weights](../../ConjectureLab/CollatzSparseFrameWeights.lean), [Partition](../../ConjectureLab/CollatzSparseFramePartition.lean), [Stability](../../ConjectureLab/CollatzSparseFrameStability.lean), [Criterion](../../ConjectureLab/CollatzSparseFrameCriterion.lean) | `gap_reduce`, `minimize`, `quotient` and `criterion`. Nonnegative partition excess is equivalent to semistability. |
| [Sums](../../ConjectureLab/CollatzSparseFrameSums.lean), [Display](../../ConjectureLab/CollatzSparseFrameDisplay.lean), [Local](../../ConjectureLab/CollatzSparseFrameLocal.lean), [Product](../../ConjectureLab/CollatzSparseFrameProduct.lean), [Point](../../ConjectureLab/CollatzSparseFramePoint.lean) | `present`, `Tiny.reduce`, `no_line`, `Tiny.distinct`, `collapse` and `point`. Only the real place pays a sum bound. |
| [Separated](../../ConjectureLab/CollatzSparseFrameSeparated.lean), [Input](../../ConjectureLab/CollatzSparseFrameInput.lean), [Bridge](../../ConjectureLab/CollatzSparseFrameBridge.lean) | `strips`, `NoBatch.intervals`, `cut_length`, `instance_of_path`, `NoBatch.cover` and the trajectory consequences. |
| [Weight](../../ConjectureLab/CollatzSparseFrameWeight.lean), [Slope](../../ConjectureLab/CollatzSparseFrameSlope.lean) | `Grouping.weight_eq`, `weight_le_partition`, `distinguished`. The maximizing slope and the dimension tie rule are attained by a partition. |
| [Detection](../../ConjectureLab/CollatzSparseFrameDetection.lean), [Greedy](../../ConjectureLab/CollatzSparseFrameGreedy.lean), [Tails](../../ConjectureLab/CollatzSparseFrameTails.lean), [Super](../../ConjectureLab/CollatzSparseFrameSuper.lean), [Unique](../../ConjectureLab/CollatzSparseFrameUnique.lean) | `Balanced.greedy`, `tails_dominate`, `supermodular`, `Distinguished.contained`, `Distinguished.unique` and `Distinguished.fibers`. |
| [Equations](../../ConjectureLab/CollatzSparseFrameEquations.lean), [Rows](../../ConjectureLab/CollatzSparseFrameRows.lean), [Transport](../../ConjectureLab/CollatzSparseFrameTransport.lean) | `Distinguished.disjoint`, `Label.basis_iff`, `Matches.scores`, `optimizer` and `Maximizer.disjoint`. All the allowed row triples are covered. |
| [Published](../../ConjectureLab/CollatzSparseFramePublished.lean) | `CanonicalIntervals.specialize`, `.input`, `.cover`, `.cycle`, `.first`, `.budget`, `.exclusion`. The old rational interval interface follows from the conclusion at the rational optimizer. |
| [Gram](../../ConjectureLab/CollatzSparseFrameGram.lean), [entry module](../../ConjectureLab/CollatzSparseFrame.lean) | `Maximizer.primitive`, `Maximizer.outside` and `partition_maximum`. The Lean conclusion is the primitive identity minor and the Gram determinant formula with integer bounds. The note gives the standard projective-height interpretation. |

## Scope of the searches

`CanonicalIntervals.exclusion` uses `Positive.Scale.fixedSearch` and `NoBatch.exclusion` uses `Positive.Scale.search`. Each equates an empty search with exclusion under a specified run budget. The underlying acceptance proofs are unconditional. The search procedures and their elementary small-budget cases are described in [the scale guide](sparse-scale-roots.md). No search over every budget is asserted to terminate, and these bounds give no general convergence decision.

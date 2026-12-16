# Lean guide to the two interval inputs and the run bounds

The entry module is [ConjectureLab.CollatzSparseScale](../../ConjectureLab/CollatzSparseScale.lean). The mathematical argument is in [Counting odd runs by charging distinct height levels](sparse-scale-bounds.md). The map is `ConjectureLab.Collatz.shortcut`. Its odd branch already includes a halving, so use $t+o$ for the ordinary clock.

## Reproducing the checks

Use the project's Lean toolchain and dependencies. Build `ConjectureLab.CollatzSparseScale`. In a separate Lean file start with

```lean
module

import ConjectureLab.CollatzSparseScale

open ConjectureLab.Collatz.Sparse.HeightGrid
open ConjectureLab.Collatz.Sparse.HeightGrid.Positive.Scale

#print RationalIntervalTheorem
#print PolynomialIntervalTheorem
#print Trigger
#print Cover
#print Allowance

#check RationalIntervalTheorem.run_indices
#check RationalIntervalTheorem.cycle_two_thirteenths
#check RationalIntervalTheorem.size_from_runs
#check fixed_exclusion
#check fixed_exclusion_small
#check PolynomialIntervalTheorem.cover
#check PolynomialIntervalTheorem.cyclic_growth
#check PolynomialIntervalTheorem.first_growth
#check PolynomialIntervalTheorem.size_from_runs
#check exclusion
#check exclusion_small

#print axioms RationalIntervalTheorem.run_indices
#print axioms RationalIntervalTheorem.cyclic_run_growth
#print axioms RationalIntervalTheorem.size_from_runs
#print axioms fixed_bound
#print axioms fixed_hit
#print axioms fixed_exclusion
#print axioms fixed_exclusion_small
#print axioms PolynomialIntervalTheorem.cover
#print axioms PolynomialIntervalTheorem.prefix_growth
#print axioms PolynomialIntervalTheorem.cyclic_growth
#print axioms PolynomialIntervalTheorem.record_growth
#print axioms PolynomialIntervalTheorem.size_from_runs
#print axioms adaptive_bound
#print axioms hit
#print axioms exclusion
#print axioms exclusion_small
```

Read both the types and the axiom lists. Each external input is a defined proposition supplied as an argument. A standard axiom list leaves that argument in the theorem type.

## Two distinct boundaries

* [`RationalIntervalTheorem`](../../ConjectureLab/CollatzSparseHeightSource.lean) is the rational three-place case of J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), *Annals of Mathematics* **177** (2013), Theorem 1.2, (1.7) and Lemma 15.3. Its forms, twisted height, exceptional subspace description, interval count, endpoint threshold and width are explicit. See the [specialization guide](sparse-height-roots.md). The published theorem itself remains external.
* [`PolynomialIntervalTheorem`](../../ConjectureLab/CollatzSparseScaleInput.lean) is the restricted specialization in [Section 4](sparse-scale-bounds.md#4-alternative-input-for-varying-systems) of the separate [manuscript on varying systems](polynomial-intervals.md), Theorem 1. The finite exceptional set is chosen before the dimension, systems and weights. Only the subspace is allowed to depend on those data. The matrices in this restricted statement have entries zero or one. This is a research assumption pending independent verification. The proof passes the stronger range normalization, the cutoff and the logarithm-base conversion through to the structured rational subspace. No inference from the published fixed-system theorem to this simultaneous assumption is made.

Both deductions work through `Positive.Scale.Cover N`. For each positive group size $m$ it supplies one set of at most $N(m)$ indices covering all qualifying segments of at most $m$ pairs. No value for the largest index is required.

## Dependency order

Module suffixes in the table follow `ConjectureLab.CollatzSparseScale`. The imported libraries include [the positive expansion](sparse-positive-roots.md), [the cycle minimum and Farey search](sparse-valley-roots.md), and the pair inequalities of [`CollatzSparseMinimumDrop`](../../ConjectureLab/CollatzSparseMinimumDrop.lean).

| Modules | Purpose |
| --- | --- |
| [Bands](../../ConjectureLab/CollatzSparseScaleBands.lean) | A finite set of dyadic levels and the inequality that charges each crossed level once. |
| [Profiles](../../ConjectureLab/CollatzSparseScaleProfiles.lean), [Grid](../../ConjectureLab/CollatzSparseScaleGrid.lean) | The one-bit loss for a whole zero run, the $17/10$ test and the $357^m$ catalog after including the exterior count. |
| [Local](../../ConjectureLab/CollatzSparseScaleLocal.lean), [Count](../../ConjectureLab/CollatzSparseScaleCount.lean) | The three places, the sum row and the initial indices for short words. Geometric summation retains $m^{16}$. |
| [Crossing](../../ConjectureLab/CollatzSparseScaleCrossing.lean), [Control](../../ConjectureLab/CollatzSparseScaleControl.lean), [Bounds](../../ConjectureLab/CollatzSparseScaleBounds.lean) | First crossing, comparison across successive groups and the cut at a minimum. `Cover` and `Allowance` appear here. |
| [Trim](../../ConjectureLab/CollatzSparseScaleTrim.lean) | Removal of all available leading zeros. `Positive.trim` and `Cover.run_failed` preserve the exact odd run count, even when the word ends before any odd input. |
| [Rate](../../ConjectureLab/CollatzSparseScaleRate.lean), [Growth](../../ConjectureLab/CollatzSparseScaleGrowth.lean) | Finite discounts and the threshold for every $c<1/(\log_2(357)\log_2(17/10))$. |
| [Input](../../ConjectureLab/CollatzSparseScaleInput.lean), [Choice](../../ConjectureLab/CollatzSparseScaleChoice.lean), [Power](../../ConjectureLab/CollatzSparseScalePower.lean) | The simultaneous premise, dyadic group choice and the ninth-power bounds in both directions. |
| [Search](../../ConjectureLab/CollatzSparseScaleSearch.lean), [Integer](../../ConjectureLab/CollatzSparseScaleInteger.lean) | Integer exponents, cycle searches, bit bounds and leading-bit panels. The shared `Positive.RunBound` infrastructure is independent of both premises. |
| [Entry module](../../ConjectureLab/CollatzSparseScale.lean) | Applications for prefixes, ordinary first visits, cycles, near returns and records. |

## Names for applications

With the opens above, let `ef : RationalIntervalTheorem`, `pi : PolynomialIntervalTheorem` and `F : Cover N`. The names of methods refer to their namespaces, independently of any chosen parameter names.

| Statement | Entry points |
| --- | --- |
| Common length indices and the raw height comparison | `ef.run_indices`, `ef.scale_cover`, `pi.cover`, `estimate`, `joined` |
| Actual odd runs and first clocks | `F.run_prefix`, `F.run_clock`, `F.loop`, `F.run_failed`, `F.run_record` |
| Fixed systems, finite and limiting estimates | `ef.run_direct`, `ef.run_observed`, `Allowance.from_pairs`, `Allowance.from_observation`, `direct`, `inverse` |
| Fixed systems, actual lengths | `ef.odd_run_growth`, `ef.first_run_growth`, `ef.cyclic_run_growth`, `ef.close_run_growth`, `ef.record_run_growth`, `ef.cycle_two_thirteenths` |
| Simultaneous systems, normalized lengths | `pi.prefix_bound`, `pi.first_bound`, `pi.cyclic_bound`, `pi.close_bound`, `Allowance.inverse_ninth` |
| Simultaneous systems, actual lengths | `pi.prefix_growth`, `pi.first_growth`, `pi.cyclic_growth`, `pi.close_growth`, `pi.record_growth` |
| Prefix sizes without a first-visit assumption | `ef.size_from_runs`, `pi.size_from_runs`, `Positive.RunBound.runs` |
| Admissible integer exponents | `fixed_bound ef k`, `adaptive_bound pi k`, `fixed_eventual`, `adaptive_ninth` |
| Period and rotated minimum | `fixed_period`, `period` |
| Soundness of a returned minimum | `fixed_hit`, `hit` |
| Completeness of a negative answer | `fixed_exclusion ef k`, `exclusion pi k` |
| Elementary completeness at small budgets | `fixed_exclusion_small` for $k<2^{57}$, `exclusion_small` for $k<2^{97}$ |
| Arithmetic calls and panels | `Positive.RunBound.calls`, `Positive.RunBound.panel`, `Positive.RunBound.panel_time` |

The exact full-input specification remains `Positive.firstTime_iff`. It characterizes success by existence of a first visit using at most the supplied number of nonempty odd runs. A negative clock answer alone cannot distinguish an infinite trajectory from a first visit requiring more runs. The panel argument retains its completion and band hypotheses.

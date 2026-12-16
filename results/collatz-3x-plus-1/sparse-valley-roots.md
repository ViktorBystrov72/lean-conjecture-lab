# Lean entry points for the valley search

Use the aggregate import [CollatzSparseValley](../../ConjectureLab/CollatzSparseValley.lean). The [search](sparse-valley-search.md) and [short certificates](sparse-valley-certificates.md) use the [run algorithms](sparse-positive-roots.md).

~~~lean
import ConjectureLab.CollatzSparseValley
open ConjectureLab.Collatz.Sparse.HeightGrid

#check Positive.fast_elementary
#check Positive.local_elementary
#check Positive.Minimum.mass_cut
#check Positive.Verified.by_minimum
#check RationalIntervalTheorem.valley_limit
#check RationalIntervalTheorem.valley_order
#check RationalIntervalTheorem.valley_fast
#check RationalIntervalTheorem.valley_screen
~~~

Write $T(2x)=x$, $T(2x+1)=3x+2$. A valley is a $0\to1$ parity change on one edge. Count the edge to the endpoint. `Positive.Nontrivial k` means that some positive-length closed walk has at most $k$ valleys and all its vertices are greater than one. `Positive.Minimum z p` records a positive minimum of a positive-length closed walk. It allows $z=1$. Neither definition requires the shortest period.

## Results with no external premises

Names in this table are relative to `ConjectureLab.Collatz.Sparse.HeightGrid.Positive`.

| Declaration | Result |
| --- | --- |
| `Minimum.positive_diff` and `Minimum.log_charge` | For a walk of length $p$ with $d$ odd inputs, $0<z(p\ln2-d\ln3)\le k$. |
| `Minimum.linear15`, `Minimum.linear14` and `Minimum.quadratic` | Three upper bounds on $z$ in terms of $k,p$. The quadratic inequality requires $p<2^{2049}$. |
| `Path.geometric` and `Path.geometric_cap` | An elementary real bound and its integer rounding for $d$. |
| `elementary_run_bound` | The exponent $e=\min\{k,1+\lceil 2k/3\rceil\}$ satisfies `RunBound k e`. |
| `RunBound.sizes`, `RunBound.clock` and `RunBound.closed` | Bounds on states, first-visit clocks, period and an occurrence of the minimum, for any admissible exponent. |
| `Farey.Valid.best` and `Farey.covers` | Existence of a bracket and minimality of its lower endpoint gap. |
| `Minimum.ray`, `Minimum.order` and `Minimum.prefix_ray` | Slope equality for large minima and an order rule with ties confined to multiples of the lower denominator. |
| `Sieve.build_eq`, `Sieve.tested` and `Sieve.count_power` | The incremental descent sieve, its cost in tested edges and its list cardinality bound. |
| `Sieve.search_hit` and `Sieve.exhaustive` | Soundness and the exact criterion for any valid cutoff on minima. |
| `Signal.safe`, `Signal.Safe.sign` and `Signal.Safe.accuracy` | The binary enclosure resolves all required signs and controls the relative loss. |
| `Farey.quick_covers` and `Farey.quick_eq` | Two maximal batches per round suffice and give the same bracket as single mediants. |
| `fastLimit_tight` and `Minimum.fast` | The compact cutoff is valid and its excess over the real gap bound is controlled up to rounding. |
| `RunBound.fast_sizes` | At most $P/2$ bits for the probe states and at most one additional bit for the next product. |
| `fast_hit`, `fast_elementary` and `fast_small` | Soundness and exactness for the elementary exponent. For $k<2^{57}$ the combined exponent also needs no interval input. |
| `Minimum.local_bound` and `screened_zero` | A necessary condition in every binary block and a test for an empty screen. |
| `proved_floor` and `local_elementary` | The checked lower range $x<3145728$ and the exact search using this range. |
| `Path.mass`, `Mass.bound` and `Minimum.mass_cost` | The common low-source count in the upper bounds on odd steps and logarithmic cost. |
| `Ratio.binary` and `Farey.row` | An integer certificate for a lower bound on the gap. |
| `Minimum.initial_cap`, `Minimum.shrink` and `Minimum.mass_cut` | An initial height limit, a one-row improvement and a row covering an interval of low-source counts. |
| `Verified.by_minimum` | With a verified range below $X$, exclusion above or at $X$ suffices. |

The [two-logarithm certificate](../../ConjectureLab/LogTwoThreeCertificate.lean), the [descent sieve](descent-sieve.md) and the [initial range proof](../../ConjectureLab/CollatzRoundRange.lean) are used through their Lean theorems. The bit-operation estimates for binary implementations are mathematical arguments in the accompanying text.

## Results using the interval theorem

For `ef : RationalIntervalTheorem` these methods use the better of the elementary exponent and the exponent from the positive expansion.

| Method | Result |
| --- | --- |
| `ef.valley_budget` | First-visit bounds for both clocks and for the number of odd inputs. |
| `ef.valley_limit` | The period bound and both the power-based and compact cutoffs on the minimum. |
| `ef.valley_order` | The order comparison for large minima at lags off the denominator lattice. |
| `ef.valley_sizes` | Bounds on operands of the arithmetic probe. |
| `ef.valley_exclusion` | Exact search with a power-based cutoff. |
| `ef.valley_fast` | Exact search with batched mediants and short integers. |
| `ef.valley_local` | Exact search including binary blocks and the initial checked range. |
| `ef.valley_screen` | A blockwise criterion for exclusion given any proved lower range. |

The hypothesis is the three-place rational specialization of J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), *Annals of Mathematics* **177** (2013), 513–590, Theorem 1.2 and Lemma 15.3. See the [height argument](sparse-height-roots.md) for the precise specialization. The formalization takes it as a proposition in the theorem statements. It provides no proof of the published interval theorem.

## Modules in dependency order

Each suffix in the table gives one file with prefix `ConjectureLab/CollatzSparseValley` and extension `.lean`.

| Suffix | Contents |
| --- | --- |
| Charge | Positive logarithmic gap, cost per pair and three size bounds. |
| Elementary | Exponents and an interface for arbitrary valid run bounds. |
| Limits | Period cutoff, minimum cutoff and operand bounds. |
| Farey | Unimodular brackets, best gap and slope rigidity. |
| Mediants | Construction by single mediants. |
| Order | Ternary comparisons on a closed walk. |
| Layers | Surviving residue classes and the size of the descent tree. |
| Sieve | Construction by updating triples. |
| Search | Exact search with the power-based cutoff. |
| Signal | Binary approximation, margin, exact signs and relative accuracy. |
| Batches | Maximal integer updates on each side of the bracket. |
| Refine | Doubling, termination and uniqueness of the bracket. |
| Compact | Search with the compact cutoff. |
| Bands | A period cutoff in each binary block. |
| Screen | Eliminating entire blocks and using any verified range. |
| Floor | Specialization to the proved lower range and the filtered search. |
| Mass | Simultaneous bounds using counts of low and high sources. |
| Rows | Integer verification of an interval of counts. |
| Empty suffix | Applications of the interval theorem. |

## Kernel checks

The [combined audit](Audit.lean) includes the dependency checks. Representative commands are

~~~lean
#print axioms Positive.Minimum.log_charge
#print axioms Positive.Farey.Valid.best
#print axioms Positive.Minimum.order
#print axioms Positive.Sieve.count_power
#print axioms Positive.Farey.quick_eq
#print axioms Positive.fastLimit_tight
#print axioms Positive.fast_elementary
#print axioms Positive.local_elementary
#print axioms Positive.proved_floor
#print axioms Positive.Minimum.mass_cut
#print axioms Positive.Verified.by_minimum
#print axioms RationalIntervalTheorem.valley_fast
#print axioms RationalIntervalTheorem.valley_screen
~~~

With Lean 4.36.0 the 112 dependency checks returned subsets of `propext`, `Classical.choice` and `Quot.sound`. The eight signature checks succeeded. The hypotheses of theorems remain visible in their types independently of the kernel dependency report.

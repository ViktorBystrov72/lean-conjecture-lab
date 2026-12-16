# Lean entry points for the height-increment bounds

The [mathematical argument](sparse-height-increments.md) uses the interval theorem of J.-H. Evertse and R. G. Ferretti, [*A further improvement of the Quantitative Subspace Theorem*](https://doi.org/10.4007/annals.2013.177.2.4), *Annals of Mathematics* **177** (2013), 513–590. The precise references are [Theorem 1.2, equations (1.3), (1.5)–(1.7)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=4) and [Lemma 15.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=55).

The single aggregate import is [CollatzSparseHeight](../../ConjectureLab/CollatzSparseHeight.lean).

~~~lean
import ConjectureLab.CollatzSparseHeight

open ConjectureLab.Collatz.Sparse
open ConjectureLab.Collatz.Sparse.HeightGrid

#check RationalIntervalTheorem.pointwise
#check RationalIntervalTheorem.cycle_growth
#check RationalIntervalTheorem.jump_clock
~~~

## External input

[CollatzSparseHeightSource](../../ConjectureLab/CollatzSparseHeightSource.lean) defines the proposition **RationalIntervalTheorem**. Its ground field is $\mathbb Q$ and its selected places are $\infty,2,3$. For each of the three places the rows are linearly independent and each row is a coordinate or the sum of all coordinates. The bound uses the floor of the published interval count, an arbitrary $0<\delta\le1$ and any real $Q\ge1$. A proper subspace is given by equations imposing zero sums over subsets of coordinates. Disjointness of these subsets and computability of the exceptional subspace are unnecessary.

The interval theorem itself is an explicit **hypothesis** of the main Lean theorems. It is a published result used in the paper proof. There is no Lean proof of this analytic input in these modules. A report of standard kernel axioms for an implication does not discharge its hypotheses. The proof of the independent two-logarithm bound used in the near-return argument is available in [LogTwoThreeCertificate](../../ConjectureLab/LogTwoThreeCertificate.lean).

The chain of implications is

$$
 \text{RationalIntervalTheorem}
 \longrightarrow \text{EvertseFerretti}
 \longrightarrow \text{Intervals}
 \longrightarrow \text{IntervalInput}
 \longrightarrow \text{exceptional scales and time bounds}.
$$

The intermediate inputs allow the combinatorial and arithmetic steps to be used separately. The first specialization selects the sum row only at $2$. The second selects $\delta=1/(8192n)$ and $Q=2^{8R}$, writes the twisted height in logarithmic form on integers and excludes the exceptional space. The third counts dyadic indices without finding the interval endpoints. The lemma `outside_finite` identifies the product away from the selected places with an explicit finite product for every nonzero rational vector.

## Statements to use

All the following names except those explicitly prefixed by another namespace are in `ConjectureLab.Collatz.Sparse.HeightGrid`.

| Name | Output and hypotheses |
| --- | --- |
| `RationalIntervalTheorem.exceptional` | A single finite set of exceptional length scales for all positive description levels, with an explicit cardinality bound. |
| `RationalIntervalTheorem.pointwise` | A cover by powers whose first copies move their sources. Short ends of length at most $s$ are permitted at level $L+2s$. Take $s=0$ for ordinary powers. |
| `RationalIntervalTheorem.blocks` | The ordinary block inequality under the familiar no-short-repeat assumption. |
| `RationalIntervalTheorem.fragments` | The same constants for periodic pieces that end in a partial copy. |
| `RationalIntervalTheorem.near` | The logarithmic bound on $p=t+r$ when relative separation fails. It uses $\lceil k/m\rceil+1$ groups. |
| `RationalIntervalTheorem.polynomial` | The integer bound $p^D\le C_0(L,D)2^k$ for arbitrary valid translated descriptions when separation fails. |
| `RationalIntervalTheorem.separation` | Relative separation for ordinary blocks when there is no short return or the source exceeds $2\cdot3^L$. |
| `RationalIntervalTheorem.near_period` | Exact equality and a period at the original source for sufficiently close endpoints with arbitrary positive source. |
| `RationalIntervalTheorem.finite_rate` and `finite_inverse` | Explicit, finite-argument rate inequalities in both directions. |
| `RationalIntervalTheorem.cycle_growth`, `record_growth`, `escape_growth` | Lower bounds in terms of the actual period or prefix length, uniform over the covering pieces. |
| `RationalIntervalTheorem.jump_clock` | The ordinary first visit and its bound in terms of the number of transitions in a successful periodic-jump certificate. |

For extra applications use `ef.specialize` for `ef : RationalIntervalTheorem`. The resulting `EvertseFerretti` has methods `description`, `translated_near`, `first_visit`, `first_errors`, `jump_count`, `jump_growth`, `cycle_error_growth`, `record_error_growth` and `escape_error_growth`. For fixed lags the methods `lag`, `first_lag`, `cycle_lag` and `record_lag` give an estimate at the original lag. Apply `Estimate.return_growth` or `Estimate.forward_growth` with the final count inequality $k\le j+1$ to remove the one extra piece.

## Source modules in dependency order

The files below are all under `ConjectureLab/`. Source names have the common prefix `CollatzSparseHeight` and suffix `.lean`. The table groups modules whose order within a row is immaterial.

| Module suffixes | Purpose |
| --- | --- |
| Translations, Grid | Bounded input and output shifts. Local heights at the three places. |
| Words, Increments, Intervals | Integer expansions and the maximizing prefix. Grouping and the delayed cut. Counting dyadic indices. |
| Selection, Evertse, Pieces | Removing zero subsums. Twisted heights and integer specialization. Exact shifts for phases, lags and predictors. |
| Profiles, Source | Height gain and the mesh sizes. General form systems and the rational interval premise. |
| Counts | Count the two monotone lists. |
| Rounding | Produce a representation on one of the counted grids. |
| Bridge | Combine dimensions, profiles and grids. Derive the two multiplicative estimates. |
| Separation | Eliminate the logarithmic denominator and derive explicit integer constants. |
| Bounds | Take binary logarithms and select the ceiling group count. |
| Rate | Finite-argument rate inequalities. |
| Leading | Uniform leading constants and relative-error thresholds. |
| Applications | Cycles, record returns, prediction errors and first visits. |
| Growth | Transfer the rates from the length ratio to the actual length. |
| Empty suffix | Public statements with the explicit rational interval theorem as input. |

## Kernel dependency checks

The [combined audit](Audit.lean) includes the dependency checks. With the aggregate module built, it can be run as a separate file. A short selection is

~~~lean
#print axioms RationalIntervalTheorem.specialize
#print axioms outside_finite
#print axioms EvertseFerretti.intervals
#print axioms Intervals.input
#print axioms RationalIntervalTheorem.exceptional
#print axioms RationalIntervalTheorem.pointwise
#print axioms RationalIntervalTheorem.near
#print axioms RationalIntervalTheorem.near_period
#print axioms RationalIntervalTheorem.finite_rate
#print axioms Estimate.actual
#print axioms RationalIntervalTheorem.cycle_growth
#print axioms RationalIntervalTheorem.record_growth
#print axioms RationalIntervalTheorem.escape_growth
#print axioms RationalIntervalTheorem.jump_clock
#print axioms EvertseFerretti.cycle_error_growth
~~~

With Lean 4.36.0 all 50 declarations in the full control list reported exactly `propext`, `Classical.choice` and `Quot.sound`. The rational-denominator extension in Section 5 of the mathematical note is a paper proof.

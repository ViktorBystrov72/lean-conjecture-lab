# Collatz first visits, cycles and escape

16 December 2026 · [Problem and earlier results](README.md) · [Lean audit](Audit.lean)

The conjecture remains open. We have neither a positive counterexample
nor an algorithm proved to return a first-arrival time or certify
nonarrival for every start. This guide separates finite theorems checked
in Lean, executable examples, and research manuscripts. The manuscripts
have not undergone independent external review.

## Prior work on local minima

As of 16 December 2026, the strongest exclusion found in our search
was **through 168 local minima**. For a nontrivial positive cycle of
the shortcut map, a local minimum corresponds to an even-to-odd edge.

| Source | What it covers |
|---|---|
| [Hercher (2023)](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/hercher5.pdf) and [corrigendum](https://cs.uwaterloo.ca/journals/JIS/VOL26/Hercher/corrigendum.pdf) | Published exclusion through 91. |
| [rStation 206, v1](https://rstation.ai/problems/collatz/papers/206/v1) | Reports exclusion through 166. |
| [rStation 247, v1, Theorem 1 and §9](https://rstation.ai/problems/collatz/papers/247/v1) | Reports exclusion of 167 and 168. Section 9 describes the remaining cases at 169. |

We have not independently verified the two computational manuscripts.
Their reported coverage still matters when choosing a research target.
Our [Lean certificates](sparse-window-masks.md) cover part of that range.
They exclude up to 30 directly and bound the minimum below $2^{71}$ for
up to 101. Exclusion through 101 also uses [Bařina's computation](https://doi.org/10.1007/s11227-025-07337-0).

Before pursuing a higher count, check for work since those versions.
If the reported bound still stands, start with the unresolved cases
at 169 in §9. Repeating the search through 101 cannot raise that bound.

## What can be calculated from the start?

Let $T(x)=x/2$ for even $x$ and $T(x)=(3x+1)/2$ for odd $x$.
If the first visit to 1 takes $t$ such shortcuts, $d$ of them on odd
inputs, its ordinary time is
$$
              D(x)=t+d=\lceil\log_2(x6^d)\rceil .
$$
The [clock identity](residue.md) leaves $d$ unknown. The following
methods give different ways to supply or constrain that missing information.

| Given | Result | Where to start |
|---|---|---|
| An upper bound $M$ to test | Decide whether the first visit uses at most $M$ odd inputs. If it does, recover both counts from one scaled product and a shorter test. | [Offset graph](offset-graph.md) · [Lean](../../ConjectureLab/CollatzOffsetBudget.lean) |
| A compressed binary numerator | Skip long parts of the input, with costs depending on the representation and the budget. | [Compressed clocks](compressed-clock.md) · [Limits of bit probes](odd-budget-probes.md) |
| A bound on the lengths of individual jumps | Find an optimal way to change the real parameter used to predict intermediate states. | [Quarter shift](quarter-grid.md) · [Lean](../../ConjectureLab/CollatzQuarterRoute.lean) |
| An input and a finite horizon | Recover the dates selected by a record test and distinguish their peak from the peak of the original trajectory. | [Carrier windows](carrier-windows.md) · [Lean](../../ConjectureLab/CollatzCarrierRates.lean) |
| The number of escaping components meeting $[1,X]$ | Determine visits and meetings throughout the square $x,y\le X$. Computing this integer in general remains open. | [First exits](harmonic-information.md) · [Lean](../../ConjectureLab/CollatzExitDecision.lean) |

For $x=11964567888947214024703$, a budget of 533 excludes a visit
within that budget. Both 534 and 600 return $t=920$, $d=534$ and
$D=1454$. A [nine-jump certificate](quarter-grid.md) for this start
uses intermediate dates chosen by a search. Its length does not
measure the cost of finding it. For an example beyond direct binary
expansion, $x=(41\cdot2^k-1)/3$ with $k=2^{160}+1$ has $D(x)=k+110$.

The [complex signal](microscopic-clock.md) gives a limit formula
through finite tests. [Quaternion precision](quaternion-precision.md)
and [octonion products](octonion-clocks.md) study what other
observations of a path retain. None supplies the missing stopping
bound for arbitrary inputs.

## What would a counterexample have to satisfy?

* [Four progressions](short-classes.md) classify the first loss
  of optimality for paths with one or two halvings between odd
  inputs. The loss occurs at depth 20. It concerns comparison with
  another path. It does not contradict convergence to 1.
* [Prior work on local minima](#prior-work-on-local-minima) compares
  the [Lean certificates](sparse-window-masks.md) with the larger
  exclusions reported in the literature.
* [Near returns](near-returns.md) restrict possible operation counts.
  At ordinary period $355504839929$ with minimum at least $2^{71}$,
  suppose the cyclic list of halving counts between odd inputs differs
  from its half-turn at exactly six positions. Writing $q$ for its
  length, the [reversing jump](half-reversal-over-fifth.md) exceeds
  $q/5$ and the [sum over the three pairs](half-total-jump.md)
  exceeds $0.31q$. All inputs at most $2^{1000000}$ lie in
  [an arc shorter than $q/5$](half-arc-fifth.md).
  See [other shifts](half-linked-density.md)
  and [the quarter-turn](half-quarter-localization.md). The period
  itself has not been excluded.
* [Primitive classes](primitive.md) and [rank layers](rank-layers.md)
  describe constraints on a component tending to infinity. A first
  exit from a finite search region cannot certify such an escape
  without additional information.

## Where the written proofs enter

[Binary fourth moments](tilted-energy.md) bound the number of starts
in any interval of $N$ consecutive positive integers that fail to fall
strictly below half their start by
$\lceil43\lceil\log_2 N\rceil/32\rceil$ shortcuts by $O(N^{15/16})$.
The argument uses the Subspace Theorem with ineffective constants.
The [integer verifier](verify_tilted_energy.py) checks the numerical
inequalities. Lean proves the deterministic reduction to a sparse
set. The exponent and [table construction](sparse-clock-table.md)
are paper results.

[Coordinate partitions](sparse-frame-partitions.md) and the
[Lean guide](sparse-frame-roots.md) separate a published interval
input from a stronger assertion for [varying systems](polynomial-intervals.md).
Their distinct consequences for runs appear in [scale bounds](sparse-scale-bounds.md).
The [interpolation theorem](sparse-root-uniform.md) and
[coefficient windows](sparse-root-windows.md) concern polynomials
over the complex numbers. The transfer to [prime divisors of starts](run-root-products.md)
is conditional on the unverified Vojta input specified in
[moving forms](vojta-moving-forms.md).

The [translated label law](terminal-joint-labels.md) uses a
[binary symmetry criterion](terminal-shift-criterion.md). Existence
of a nonzero symmetry remains open. For the ternary Syracuse law see
[pointwise limits](ternary-envelope.md), [rational arguments](ternary-rationals.md),
[the maximum cylinder](ternary-maximum.md) and [the critical window](ternary-transition.md).
The last argument uses an external manuscript as specified there.

## Reproduce the checks

From the repository root run the following commands with the project
Lean toolchain and Python 3.13. Check the theorem types alongside the
axiom lists. Hypotheses passed as arguments remain hypotheses even
when all reported axioms are standard.

~~~sh
lake build
lake env lean --trust=0 -DwarningAsError=true results/collatz-3x-plus-1/Audit.lean
cd results/collatz-3x-plus-1
python3.13 -B -m unittest discover -v
python3.13 -B verify_offset_graph.py 11964567888947214024703 --max-odd 534
python3.13 -B verify_window_clock.py 11964567888947214024703 --horizon 1024 --jump 122
python3.13 -B verify_tilted_energy.py
python3.13 -B verify_joint_shifts.py
python3.13 -B verify_ternary_maximum_refined.py
~~~

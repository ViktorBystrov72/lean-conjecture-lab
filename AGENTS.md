# Collatz research

These instructions apply to every Collatz investigation in this repository,
including calculations, Lean proofs and work assigned to other agents.

## Before starting or resuming an investigation

1. Read the [research guide](results/collatz-3x-plus-1/research-guide.md)
   and check what this repository already establishes.
2. Look for the strongest comparable results worldwide. Check published
   papers, recent preprints, corrections, public proof repositories and
   [rStation](https://rstation.ai/problems/collatz/papers). Read the relevant
   theorem statements and limitations. Compare the map, units, quantifiers,
   assumptions and range. Distinguish reported claims from verified results.
3. Before launching a search, writing a proof or delegating work, record in
   the research log or task thread the date, source links and versions, the
   strongest known result, the remaining gap and the exact advance sought.
   Explain how the proposed work uses or extends the earlier results.
   Include this comparison in each assignment. Track who owns each gap.
4. If prior work already covers the target, skip it. If overlap becomes
   apparent during a run, stop the overlapping work, inform affected agents
   and redirect effort to an unresolved case. Refresh the comparison before
   reporting novelty. If a source is unavailable, look for another version
   and state any remaining uncertainty about overlap.

Treat credible unverified claims as prior work for planning. State any
reliance on them explicitly. A new implementation or a Lean formalization
of a weaker bound does not advance the numerical bound. Reproduce known
work only when requested or when a specific step is indispensable to a
stronger result. In the latter case, identify that dependency first and
limit the check to what the stronger result needs.

For example, [the local minimum comparison](results/collatz-3x-plus-1/research-guide.md#prior-work-on-local-minima)
records a reported exclusion through 168. Do not target 101 again.
Check for subsequent advances before choosing 169 or any higher target.

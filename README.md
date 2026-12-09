# Lean Conjecture Lab

Proofs and counterexamples to published mathematical questions. Each entry links to the original statement, explains the argument, and identifies the theorem checked by Lean.

## Results

| Question | Result | Lean |
| --- | --- | --- |
| [OEIS A250346](https://oeis.org/A250346) · Arrays with bounded entries and multiplicity | [Proof of Hardin’s recurrence for every length and Barker’s generating function](results/oeis-a250346/) | ✅ [Recurrence](ConjectureLab/ShiftedArrays.lean) · [Generating function](ConjectureLab/ShiftedArraysSeries.lean) |
| [O'Rourke's 3D sofa](https://mathoverflow.net/questions/246914) · Two turns in perpendicular planes | [Connected volume 1.925209305656… and upper bound 2.329 for lengths ≥ 4, with stabilization for lengths ≥ 6](results/orourke-3d-sofa/) | [Motion and transfer lemmas](results/orourke-3d-sofa/Motion.lean) · [Stencil](results/orourke-3d-sofa/tang/Stencil.lean) · [Continuous chord obstruction](results/orourke-3d-sofa/upper/WallSwitch.lean) |

✅ means Lean checked the full statement in the result column. The result page credits the original authors and documents the scope of the literature search.

## Verify

From a clone with [Elan](https://lean-lang.org/install/) and Python 3 installed, run the following commands. The repository pins Lean and Mathlib to version 4.36.0.

```sh
lake exe cache get Mathlib.Algebra.BigOperators.Fin Mathlib.Data.Fintype.BigOperators Mathlib.Tactic.FinCases Mathlib.RingTheory.PowerSeries.Basic Mathlib.Tactic.Ring
lake build
lake env lean results/oeis-a250346/Audit.lean
lake env leanchecker ConjectureLab.ShiftedArrays
lake env leanchecker ConjectureLab.ShiftedArraysSeries
python3 results/oeis-a250346/verify.py
```

The Python check runs offline. To compare against the 210 published values, download the [OEIS table](https://oeis.org/A250346/b250346.txt) and pass its path to the script with `--b-file`.

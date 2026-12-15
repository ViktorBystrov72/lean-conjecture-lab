import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A rotation budget for ordinary attainment

Finite statements of ROTATION_BUDGET.md.  The metric lemma is the
triangle inequality along a path of rotations.  The counting lemma
turns a bound on the total rotation into a bound on the number of
blocks of the attainment criterion.  The last four statements compare
the certified double-screw volume with the rounded lower bound
from BOLT_EXTENSION.md; they are cross multiplied so that the
kernel only has to compare integers.
-/

namespace OrourkeSofa.RotationBudget

/-- The distance between two points of a path of rotations is at most
the sum of the bounds on the steps between them.  This is the
diameter of an arc of length `r`, used to turn a rotation budget into
a bound on the number of blocks. -/
theorem path_bound {X : Type*} [MetricSpace X] {f : ℕ → X} {g : ℕ → ℝ}
    (hstep : ∀ i, dist (f i) (f (i+1)) ≤ g i) (i n : ℕ) :
    dist (f i) (f (i + n)) ≤ ∑ k ∈ Finset.range n, g (i + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : dist (f i) (f (i + Nat.succ n))
          ≤ dist (f i) (f (i + n)) + dist (f (i + n)) (f (i + Nat.succ n)) :=
        dist_triangle _ _ _
      have h2 : dist (f (i + n)) (f (i + Nat.succ n)) ≤ g (i + n) := by
        have h := hstep (i + n)
        rwa [show i + n + 1 = i + Nat.succ n by omega] at h
      linarith

/-- Consecutive arcs of a path of total length at most `L`, in which every
arc but the last has length exactly `r`, number at most `L / r + 1`. -/
theorem arc_count {L r k : ℝ} (hr : 0 < r) (hk : 1 ≤ k) (hfull : (k - 1) * r ≤ L) :
    k ≤ L / r + 1 := by
  have hk0 : 0 ≤ k - 1 := by linarith
  have hpos : 0 ≤ (k - 1) * r := mul_nonneg hk0 hr.le
  have hL : 0 ≤ L := by linarith
  have h : k - 1 ≤ L / r := (le_div_iff₀ hr).2 hfull
  linarith

/-- The certified double-screw volume is strictly below the published
certified lower bound for the same corridor.  The statement is cross
multiplied. -/
theorem double_screw_below :
    82249929726018575 * 1000000 < 1929463 * 42717469848109056 := by
  norm_num

/-- The gap between the two certified volumes exceeds four thousandths. -/
theorem volume_gap :
    1929463 * 42717469848109056 - 82249929726018575 * 1000000
      > 4 * 42717469848109056 * 1000000 / 1000 := by
  norm_num

/-- The tolerance of the attainment criterion, divided by the volume gap,
exceeds `17897`. This concerns only the volume term. The cover error
must also be included when testing a finite level. -/
theorem level_threshold :
    17897 * (1929463 * 42717469848109056 - 82249929726018575 * 1000000)
      < 72 * 42717469848109056 * 1000000 := by
  norm_num

/-- Arithmetic bound for a list of length at most 4.502 with one transfer
and an extra unit of slack. It assumes a bound on the list itself. -/
theorem block_budget : ∀ j : ℕ, j ≤ 12 →
    (1 : ℝ) + (4502 / 1000) * (2 : ℝ) ^ j + 2 ≤ 18444 := by
  intro j hj
  have h2 : (2 : ℝ) ^ j ≤ 4096 := by
    interval_cases j <;> norm_num [pow_succ]
  nlinarith

#print axioms path_bound
#print axioms arc_count
#print axioms double_screw_below
#print axioms volume_gap
#print axioms level_threshold
#print axioms block_budget

end OrourkeSofa.RotationBudget

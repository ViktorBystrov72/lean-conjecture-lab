module

public import ConjectureLab.CollatzJointHigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite means of the charges from a general starting offset
-/

@[expose] public section
namespace ConjectureLab.Collatz.Rounding

open Filter Finset Partners ResidueBounds Joint

noncomputable section

/-- Expected charge of the next n inverse steps started at r. -/
def budget (n : ℕ) (r : ℝ) := ∑ j ∈ range n, tree j charge r / 2

theorem budget_zero (r : ℝ) : budget 0 r = 0 := by simp [budget]

theorem budget_succ (n : ℕ) (r : ℝ) :
    2 * budget (n+1) r = budget n (2*r) + budget n (back r) + charge r := by
  unfold budget
  rw [sum_range_succ',mul_add,mul_sum,← sum_add_distrib]
  simp only [tree,averageStep]
  ring_nf

theorem budget_cap {r : ℝ} (h : 2 ≤ r) (n : ℕ) : budget n r ≤ potential r := by
  induction n generalizing r with
  | zero =>
    rw [budget_zero,potential]
    have : 0 < r := by linarith
    positivity
  | succ n ih =>
    linarith only [budget_succ n r,ih (show 2 ≤ 2*r by linarith),
      ih (back_floor r),two_branch h]

theorem budget_eq (n : ℕ) : budget n 2 = ∑ j ∈ range n, amount j := by
  simp only [amount_eq,mean_tree,budget]

theorem remainder (m n : ℕ) {c a : ℝ} (h : ∀ n, budget n 2 ≤ c)
    (l : a ≤ budget m 2) : ∑ i ∈ range n, amount (m+i) ≤ c-a := by
  have b := h (m+n)
  rw [budget_eq,sum_range_add,← budget_eq] at b
  linarith only [b,l]

end
end ConjectureLab.Collatz.Rounding

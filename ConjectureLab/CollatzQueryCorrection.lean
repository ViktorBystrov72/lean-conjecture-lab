module

public import ConjectureLab.CollatzQueryOrbitSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Corrections of arbitrary order

The i-th correction only reads i+1 ternary digits. A correction is
signed, and its bound is independent of the length of the path.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

noncomputable section

open Finset Frontier

variable {i y : ℕ} {C : ℝ} {f : ℕ → ℝ}

def defect (f : ℕ → ℝ) (y : ℕ) := oddRow f y - f y

def coeff : ℕ → ℕ → ℝ
  | 0 => baseRow
  | i+1 => primitive (period (i+1)) (defect (coeff i))

def budget : ℕ → ℝ
  | 0 => 1
  | i+1 => 8*3^(i+1)*budget i

theorem budget_pos (i : ℕ) : 0 < budget i := by
  induction i with
  | zero => rw [budget]; exact one_pos
  | succ i ih => rw [budget]; positivity

theorem coeff_row (i : ℕ) : Row (i+1) (coeff i) := by
  induction i with
  | zero => exact base_row
  | succ i ih => exact ih.error.primitive _

theorem defect_le (b : ∀ y, |f y| ≤ C) (y : ℕ) : |defect f y| ≤ 4*C := by
  have p := (abs_nonneg (f y)).trans (b y)
  refine (abs_sub _ _).trans ?_
  unfold oddRow
  split
  · rw [abs_mul,abs_of_pos (show (0:ℝ) < 3 by norm_num)]
    linarith only [b (parent y),b y]
  rw [abs_zero]
  linarith only [p,b y]

theorem coeff_le (i y : ℕ) : |coeff i y| ≤ budget i := by
  induction i generalizing y with
  | zero => simp only [coeff,budget,baseRow]; split <;> simp
  | succ i ih =>
    rw [coeff,budget]
    refine (primitive_bound (period_pos _) (by have := budget_pos i; positivity)
      (defect_le ih) y).trans ?_
    rw [period]
    push_cast
    exact le_of_eq (by ring)

/-- The residual in one order is a difference in the next order. -/
theorem coeff_diff (i y : ℕ) :
    coeff (i+1) y - coeff (i+1) (2*y) = defect (coeff i) y := by
  have a := coeff_row i
  by_cases u : 3 ∣ y
  · rw [(coeff_row (i+1)).zero y u,(coeff_row (i+1)).zero (2*y) (by omega),sub_zero]
    exact (a.error.zero _ u).symm
  rw [coeff]
  exact primitive_diff (period_pos _)
    ((a.error.doubling_sum u).trans a.balanced)

theorem coeff_step (i y : ℕ) :
    coeff (i+1) (2*y) + oddRow (coeff i) y = coeff (i+1) y + coeff i y := by
  have e := coeff_diff i y
  unfold defect at e
  linarith only [e]

theorem base_double (y : ℕ) : baseRow (2*y) = baseRow y := by
  unfold baseRow
  split_ifs <;> first | rfl | omega

end
end ConjectureLab.Collatz.Census

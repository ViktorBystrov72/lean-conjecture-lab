module

public import ConjectureLab.CollatzRoundBudget
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exact integral recurrence for the spent part of the budget
-/

@[expose] public section
namespace ConjectureLab.Collatz.Rounding

open Filter Finset ResidueBounds Joint

noncomputable section

/-- At r = a/b the value is 6^k times b times the expected charge. -/
def paid : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | k+1,a,b => 3*paid k (2*a) b + paid k (max (6*b) (2*a-b)) (3*b) +
      6^k*(7*b-2*a)

theorem paid_charge {a b : ℕ} (p : 0 < b) :
    3*b*charge ((a : ℝ)/b) = (↑(7*b-2*a : ℕ) : ℝ) := by
  have q : (0 : ℝ) < b := by exact_mod_cast p
  rw [charge,mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 3*b),mul_zero]
  have e : 3*(b:ℝ)*((7-2*((a:ℝ)/b))/3) = 7*b-2*a := by field_simp
  rw [e]
  rcases le_total (2*a) (7*b) with l|l
  · have : 2*(a:ℝ) ≤ 7*b := by exact_mod_cast l
    rw [Nat.cast_sub l,max_eq_right (sub_nonneg.mpr this)]
    push_cast
    rfl
  have : 7*(b:ℝ) ≤ 2*a := by exact_mod_cast l
  rw [Nat.sub_eq_zero_of_le l,Nat.cast_zero,max_eq_left (sub_nonpos.mpr this)]

theorem paid_spec (k : ℕ) {a b : ℕ} (p : 0 < b) (h : 2*b ≤ a) :
    (paid k a b : ℝ) = 6^k * b * budget k ((a:ℝ)/b) := by
  induction k generalizing a b with
  | zero => simp [paid,budget_zero]
  | succ k ih =>
    rw [paid,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      ih p (by omega),ih (by omega : 0 < 3*b) (by omega),Nat.cast_mul (6^k),
      Nat.cast_pow,Nat.cast_ofNat,pow_succ,← paid_charge p,Nat.cast_mul 3 b,Nat.cast_ofNat,
      ← back_frac p h,Nat.cast_mul 2 a,Nat.cast_ofNat,mul_div_assoc]
    have e := budget_succ k ((a:ℝ)/b)
    linear_combination -3 * 6^k * (b:ℝ) * e

theorem budget_lower {k m : ℕ} (l : m*6^k ≤ 10000*paid k 2 1) :
    (m : ℝ)/10000 ≤ budget k 2 := by
  have h : (m : ℝ)*6^k ≤ 10000*(paid k 2 1 : ℝ) := by exact_mod_cast l
  rw [paid_spec _ (by decide) (by decide),Nat.cast_one,mul_one,div_one,Nat.cast_ofNat] at h
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<6^k)
  linarith only [h]

end
end ConjectureLab.Collatz.Rounding

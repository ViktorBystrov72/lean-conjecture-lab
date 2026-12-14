module

public import ConjectureLab.CollatzDescentCountRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An exact expression for the additive correction

An odd input contributes the reciprocal of the slope before
the step to three times the normalized endpoint. Upper bounds
follow either from a known lower slope or from elapsed time.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

theorem step_exact (x : ℕ) :
    3*(shortcut x : ℝ) = Peaks.slope 1 x * (3*(x : ℝ) + oddSteps 1 x) := by
  rcases Nat.even_or_odd x with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [← two_mul,(Flux.even_rule j).1,(Flux.even_rule j).2]
    simp [oddSteps]
    ring
  rw [(Flux.odd_rule j).1,(Flux.odd_rule j).2]
  simp [oddSteps]
  ring

def correction (k x : ℕ) : ℝ :=
  ∑ i ∈ range k, (oddSteps 1 (orbit shortcut i x):ℝ) / Peaks.slope i x

theorem endpoint (k x : ℕ) :
    3*(orbit shortcut k x:ℝ) = Peaks.slope k x * (3*x + correction k x) := by
  induction k with
  | zero => simp [correction,orbit]
  | succ k ih =>
    have e : correction (k+1) x = correction k x +
        oddSteps 1 (orbit shortcut k x) / Peaks.slope k x := by
      rw [correction,correction,sum_range_succ]
    rw [e,slope_add,shortcut_orbit_add]
    change 3*(shortcut (orbit shortcut k x):ℝ) = _
    rw [step_exact,ih]
    have a := slope_pos k x
    field_simp
    ring

theorem correction_charge (h : ∀ i < k, m ≤ Peaks.slope i x) :
    m*correction k x ≤ oddSteps k x := by
  induction k with
  | zero => simp [correction,oddSteps]
  | succ k ih =>
    rw [correction,sum_range_succ,mul_add,oddSteps_add,Nat.cast_add]
    refine add_le_add (ih (fun i b => h i (by omega))) ?_
    refine (mul_le_mul_of_nonneg_right (h k (Nat.lt_succ_self _))
      (div_nonneg (Nat.cast_nonneg _) (slope_pos _ _).le)).trans_eq ?_
    rw [mul_div_cancel₀ _ (slope_pos _ _).ne']

theorem reciprocal_cap (k x : ℕ) : 1 / Peaks.slope k x ≤ (2:ℝ)^k := by
  rw [Peaks.slope,InverseMass.gain,div_div_eq_mul_div,one_mul]
  exact div_le_self (by positivity) (one_le_pow₀ (by norm_num))

theorem correction_cap (k x : ℕ) : correction k x + 1 ≤ 2^k := by
  induction k with
  | zero => simp [correction]
  | succ k ih =>
    have a : (oddSteps 1 (orbit shortcut k x):ℝ) ≤ 1 := by exact_mod_cast oddSteps_le 1 _
    have b := (div_le_div_of_nonneg_right a (slope_pos k x).le).trans (reciprocal_cap k x)
    unfold correction at ih ⊢
    rw [sum_range_succ,pow_succ]
    linarith only [ih,b]

end
end Descent
end ConjectureLab.Collatz

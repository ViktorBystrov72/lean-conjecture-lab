module

public import ConjectureLab.CollatzHistorySeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The largest limiting mark at a fixed vertex
-/

@[expose] public section
namespace ConjectureLab.Collatz.Histories

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods Profiles
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

variable {w : ℕ → ℕ}

/-- Largest limiting mark among unit histories ending here. -/
def bound (z : ℕ) := 1 - residual z * survival z

/-- Limiting mark of a specified history. -/
def reward (w : ℕ → ℕ) := mark (w 0) + value w * survival (w 0)

theorem bound_eq (z : ℕ) : bound z = mark z + ceiling z * survival z := by
  rw [bound,mark,Increments.residual]
  ring

theorem mark_strict (u : ¬3 ∣ z) (a : InjectiveOrbit z) : mark z < bound z := by
  rw [bound_eq]
  exact lt_add_of_pos_right _ (mul_pos
    ((by norm_num : (0:ℝ) < 1/16).trans_le (Increments.lower u))
    ((survival_positive_iff (by omega : 0 < z)).mpr a))

theorem bound_mono (u : ¬3 ∣ x) (p : Path t d x z) : bound x ≤ bound z := by
  rw [bound,bound,← gain_balance p]
  have b := mul_le_mul_of_nonneg_right (residual_path u p) (survival_bounds z).1
  linarith only [b]

theorem bound_le (u : ¬3 ∣ z) : bound z ≤ summit z := by
  have p : 0 < z := by omega
  obtain ⟨i,b,_,h⟩ := late_base p 0
  rw [← summit_tail p i,summit_exact h]
  exact bound_mono u (show Path i (oddSteps i z) z (orbit shortcut i z) from ⟨rfl,rfl⟩)

theorem History.mark_eq (h : History z w) (i : ℕ) :
    mark (w i) = mark z + credit w i * survival z := by
  rw [mark_path (h.path i),credit,h.start,mark]
  ring

theorem History.bound_eq (h : History z w) (i : ℕ) :
    bound (w i) = mark z + cap w i * survival z := by
  rw [Histories.bound_eq,h.mark_eq,← gain_balance (h.path i),cap,width,slope]
  ring

theorem History.reward_limit (h : History z w) :
    Tendsto (fun i => mark (w i)) atTop (nhds (reward w)) := by
  rw [reward,h.start]
  exact ((h.credit_limit.mul_const (survival z)).const_add (mark z)).congr'
    (Eventually.of_forall fun i => (h.mark_eq i).symm)

theorem History.reward_le (h : History z w) : reward w ≤ bound z := by
  rw [reward,h.start,Histories.bound_eq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h.bounds.2 (survival_bounds z).1)

theorem History.reward_eq (h : History z w) (a : InjectiveOrbit z) :
    reward w = bound z ↔ value w = ceiling z := by
  have p := h.target
  have s := (survival_positive_iff (show 0 < z by omega)).mpr a
  rw [reward,h.start,Histories.bound_eq,add_right_inj,mul_left_inj' s.ne']

theorem branch_reward (u : ¬3 ∣ z) : reward (branch z) = bound z := by
  rw [reward,(branch_spec u).2,(branch_spec u).1.start,bound_eq]

end
end ConjectureLab.Collatz.Histories

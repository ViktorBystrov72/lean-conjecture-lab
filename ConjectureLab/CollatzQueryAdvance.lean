module

public import ConjectureLab.CollatzJointProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The ternary increment read from a shortcut endpoint
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Query

noncomputable section

open Finset Filter Savings InverseMass Real ResidueBounds Joint Delays

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

/-- Number of extra odd inputs to request. The integer quotient also works at y = 1. -/
def advance (y : ℕ) := Nat.log 3 (3*y/2)

def jump (x j : ℕ) := j + advance (endpoint x j)

theorem advance_le (p : 0 < y) : advance y ≤ k ↔ y < 2*3^k := by
  have h : 0 < 3*y/2 := by omega
  rw [advance,← Nat.lt_succ_iff,Nat.log_lt_iff_lt_pow (by decide) h.ne',
    Nat.div_lt_iff_lt_mul (by decide : 0 < 2),pow_succ']
  omega

theorem advance_lt (h : 0 < k) : advance y < k ↔ y < 2*3^(k-1) := by
  rcases y.eq_zero_or_pos with rfl|p
  · simp [advance,h]
  rw [← advance_le p]
  omega

theorem advance_upper (p : 0 < y) : y < 2*3^advance y :=
  (advance_le p).mp le_rfl

theorem advance_lower (p : 0 < y) : 2*3^advance y ≤ 3*y := by
  have h := Nat.pow_log_le_self 3 (show 3*y/2 ≠ 0 by omega)
  rw [Nat.le_div_iff_mul_le (by decide)] at h
  rw [advance,mul_comm]
  exact h

theorem advance_zero (p : 0 < y) : advance y = 0 ↔ y = 1 := by
  rw [← Nat.le_zero,advance_le p,pow_zero]
  omega

theorem advance_strict (p : 1 < y) : 0 < advance y :=
  Nat.pos_of_ne_zero (fun e => p.ne' ((advance_zero (by omega)).mp e))

theorem advance_high (h : 16384 ≤ y) : 9 ≤ advance y := by
  by_contra! l
  have a := (advance_lt (by decide : 0 < 9)).mp l
  norm_num at a
  omega

theorem advance_mono : Monotone advance := by
  intro y z l
  unfold advance
  exact Nat.log_mono_right (by omega)

theorem jump_self (p : 0 < x) : jump x j = j ↔ endpoint x j = 1 := by
  rw [jump,Nat.add_eq_left,advance_zero (show 0 < endpoint x j from shortcut_positive p _)]

theorem jump_step (x j : ℕ) : j ≤ jump x j := Nat.le_add_right _ _

end
end Query
end ConjectureLab.Collatz

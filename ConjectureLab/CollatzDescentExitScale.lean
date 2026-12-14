module

public import ConjectureLab.CollatzDescentExitEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The two scales associated with an exit height

The start 2^k-1 reaches 3^k-1 in k shortcut steps.
Consequently the scale of the least start is bounded by
the ternary length of the height threshold.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

theorem rate_lower : 3/2 < rate := by
  have a := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<1/2)
    (by norm_num) critical_lt.le
  rw [Real.rpow_one] at a
  have b := Real.one_lt_rpow (by norm_num : (1:ℝ)<3/2) critical_pos
  rw [rate,factor]
  linarith only [a,b]

def scale : ℝ := 2^saving

theorem scale_pos : 0 < scale := by unfold scale; positivity

theorem scale_eq : scale = 4/rate := by
  rw [scale,saving,Real.rpow_sub (by norm_num),base_eq]
  norm_num

theorem scale_lt : scale < 3 := by
  rw [scale_eq,div_lt_iff₀ rate_pos]
  linarith only [rate_lower]

theorem scale_gt : 1 < scale := Real.one_lt_rpow (by norm_num) saving_pos

def digits (B : ℕ) := Nat.log 3 (B+1)

theorem height_low (B : ℕ) : 3^digits B ≤ B+1 := Nat.pow_log_le_self 3 (by omega)

theorem height_high (B : ℕ) : B+1 < 3^(digits B+1) :=
  Nat.lt_pow_succ_log_self (by decide) _

theorem bit_bound (B : ℕ) : Nat.log 2 B + 1 ≤ 2*(digits B+1) := by
  rcases eq_or_ne B 0 with rfl|b
  · simp [digits]
  apply Nat.succ_le_of_lt
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  rw [pow_mul]
  exact (Nat.pow_log_le_self _ b).trans_lt
    (((Nat.lt_succ_self B).trans (height_high B)).trans_le
      (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _))

theorem least_digits (B : ℕ) : Flux.least B < 2^(digits B+1) := by
  let k := digits B+1
  have z : 1 < (2:ℕ)^k := one_lt_pow₀ (by decide) (by unfold k; omega)
  have b : 2^k - 1 + 1 = 2^k := Nat.sub_add_cancel z.le
  have e := shortcut_odd_run (show 2^k ∣ 2^k-1+1 by rw [b])
  rw [b,mul_comm (3^k)] at e
  have l : orbit shortcut k (2^k-1)+1 = 3^k := Nat.eq_of_mul_eq_mul_left (by positivity) e
  have m : B < orbit shortcut k (2^k-1) := by
    have := height_high B
    unfold k at *
    omega
  exact (Flux.Above.lower ⟨by omega,k,m⟩).trans_lt (by change 2^k-1 < 2^k; omega)

theorem least_scale (B : ℕ) : (Flux.least B:ℝ)^saving ≤ scale^(digits B+1) := by
  rw [scale,Real.rpow_pow_comm (by norm_num)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (least_digits B).le) saving_pos.le

end
end Descent
end ConjectureLab.Collatz

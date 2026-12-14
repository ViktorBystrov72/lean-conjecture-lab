module

public import ConjectureLab.CollatzDescentReflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Moment inequalities for reflection at zero

Reflection adds the overshoot to the first moment. It costs
at most the largest possible overshoot times this same
quantity in the second moment. The third moment only needs
an upper estimate.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

def overshoot (v : ℝ) := rightProb * max 0 (fall-v)

theorem overshoot_nonneg (v : ℝ) : 0 ≤ overshoot v :=
  mul_nonneg right_pos.le (le_max_left _ _)

theorem update_linear (v : ℝ) : update id v = v + overshoot v := by
  simp only [update,id_eq,overshoot]
  have e := congrArg (fun t : ℝ => t*v) probs
  rcases le_total fall v with h|h
  · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
    linarith only [e,centered]
  rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
  linarith only [e,centered]

theorem update_square (v : ℝ) :
    update (fun u => u^2) v + rightProb * (max 0 (fall-v))^2 = v^2 + rise*fall := by
  have a := congrArg (fun t : ℝ => t*v^2) probs
  have b := congrArg (fun t : ℝ => t*v) centered
  unfold update
  rcases le_total fall v with h|h
  · rw [max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr h)]
    linarith only [a,b,variance]
  rw [max_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonneg.mpr h)]
  linarith only [a,b,variance]

theorem square_upper (v : ℝ) :
    update (fun u => u^2) v ≤ v^2 + rise*fall :=
  (le_add_of_nonneg_right (mul_nonneg right_pos.le (sq_nonneg _))).trans_eq (update_square v)

theorem square_lower (h : 0 ≤ v) :
    v^2 + rise*fall ≤ update (fun u => u^2) v + fall * overshoot v := by
  have a := max_le fall_pos.le (sub_le_self fall h)
  rw [← update_square,overshoot,mul_left_comm fall,sq (max _ _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right a (le_max_left _ _)) right_pos.le)

theorem clipped_cube (h : 0 ≤ v) :
    (max 0 (v-fall))^3 ≤ (v-fall)^3 + fall^3 := by
  rcases le_total fall v with a|a
  · rw [max_eq_right (sub_nonneg.mpr a)]
    exact le_add_of_nonneg_right (pow_nonneg fall_pos.le _)
  rw [max_eq_left (sub_nonpos.mpr a)]
  linarith only [pow_le_pow_left₀ (sub_nonneg.mpr a) (sub_le_self fall h) 3]

theorem cube_upper (h : 0 ≤ v) :
    update (fun u => u^3) v ≤ v^3 + 3*(rise*fall)*v + leftProb*rise^3 := by
  have a := congrArg (fun t : ℝ => t*v^3) probs
  have b := congrArg (fun t : ℝ => t*v^2) centered
  have c := congrArg (fun t : ℝ => t*v) variance
  unfold update
  linarith only [a,b,c,mul_le_mul_of_nonneg_left (clipped_cube h) right_pos.le]

end
end Descent
end ConjectureLab.Collatz

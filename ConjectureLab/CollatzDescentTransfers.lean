module

public import ConjectureLab.CollatzDescentProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Relating the depth and the mixed moment

Reflection can erase at most a constant times the overshoot
from the exponential test. Conversely the overshoot is
bounded by half the value of this test before reflection.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

open Real

theorem clip_error (h : 0 ≤ v) :
    rightProb * profile (v-fall) ≤
      rightProb * profile (max 0 (v-fall)) + 15/4 * overshoot v := by
  rcases le_total fall v with a|a
  · rw [max_eq_right (sub_nonneg.mpr a)]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (overshoot_nonneg _))
  have g := profile_error (sub_nonneg.mpr a) (sub_le_self fall h)
  rw [neg_sub] at g
  rw [max_eq_left (sub_nonpos.mpr a),overshoot,max_eq_right (sub_nonneg.mpr a),
    show profile 0 = 1 by simp [profile]]
  linarith only [mul_le_mul_of_nonneg_left g right_pos.le]

theorem profile_lower (h : 0 ≤ v) :
    40/31 * profile v ≤ update profile v + 15/4 * overshoot v := by
  have b : 40/31 ≤ 5/(2*rate) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) rate_pos)]
    linarith only [rate_rational]
  refine (mul_le_mul_of_nonneg_right b (profile_pos v).le).trans ?_
  rw [← profile_free,update,add_assoc]
  exact add_le_add le_rfl (clip_error h)

theorem mixed_payment (k : ℕ) :
    9/31 * mixed critical k ≤ 15/4 * expect k overshoot := by
  have h := expect_mono (fun _ a => profile_lower a) k
  rw [expect_mul,expect_add,expect_mul,← expect_step,expect_profile,expect_profile] at h
  linarith only [h,mixed_anti (Nat.le_succ k)]

theorem depth_payment (k : ℕ) : depth (k+1) ≤ depth k + 1/2 * mixed critical k := by
  have h := expect_mono (fun _ a => profile_mark a) k
  rw [expect_mul,expect_profile] at h
  rw [depth_step]
  exact add_le_add le_rfl h

theorem depth_interval (k n : ℕ) :
    depth (k+n) ≤ depth k + n * (1/2 * mixed critical k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,Nat.cast_succ]
    linarith only [ih,depth_payment (k+n),mixed_anti (Nat.le_add_right k n)]

theorem mixed_cumulative (k : ℕ) :
    9/31 * (∑ i ∈ range k, mixed critical i) ≤ 15/4 * depth k := by
  induction k with
  | zero => simp [depth_zero]
  | succ k ih =>
    rw [sum_range_succ,depth_step]
    linarith only [ih,mixed_payment k]

end
end Descent
end ConjectureLab.Collatz

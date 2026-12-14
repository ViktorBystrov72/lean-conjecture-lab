module

public import ConjectureLab.CollatzDescentUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An inequality in the reverse direction

Charge a decrease in the mixed moment to the new minimum.
The coefficient tends to zero when the two exponents meet.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

theorem mix_pos (a : 0 < m) (l : m ≤ w) (q s : ℝ) : 0 < mix q s w m :=
  mul_pos (Real.rpow_pos_of_pos (a.trans_le l) _) (Real.rpow_pos_of_pos a _)

theorem mix_drop (h : s ≤ q) (a : 0 < m) (l : m*(1/2) ≤ w) :
    mix q s w m ≤ mix q s w (min m w) + (2^(q-s)-1)*(min m w)^q := by
  have b : 0 < w := (by positivity : 0 < m*(1/2)).trans_le l
  rcases le_total m w with u|u
  · rw [min_eq_left u]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr
      (Real.one_le_rpow (by norm_num) (sub_nonneg.mpr h))) (by positivity))
  rw [min_eq_right u,mix_same b]
  have k := Real.rpow_le_rpow a.le (show m ≤ 2*w by linarith) (sub_nonneg.mpr h)
  rw [Real.mul_rpow (by norm_num) b.le] at k
  refine (mul_le_mul_of_nonneg_left k (Real.rpow_nonneg b.le s)).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_add b,add_sub_cancel]
  ring

theorem mix_step (h : s ≤ q) (a : 0 < m) (l : m ≤ w) :
    factor s * mix q s w m ≤
      children (mix q s) w m + (2^(q-s)-1)*children (fun _ y => y^q) w m := by
  rw [← mix_free (a.le.trans l),children,children,mul_add,add_add_add_comm]
  exact add_le_add (mix_drop h a (by linarith only [l]))
    (mix_drop h a (by linarith only [l,a]))

def joint (q s : ℝ) (k : ℕ) := total k (mix q s)

theorem joint_zero (q s : ℝ) : joint q s 0 = 1 := by simp [joint,total_zero,mix]

theorem joint_nonneg (q s : ℝ) (k : ℕ) : 0 ≤ joint q s k := by
  unfold joint total
  exact sum_nonneg (fun x _ => (mix_pos (low_pos k x) (low_le le_rfl) _ _).le)

theorem joint_step (h : s ≤ q) (k : ℕ) :
    factor s * joint q s k ≤ joint q s (k+1) + (2^(q-s)-1)*mass q (k+1) := by
  rw [joint,joint,mass,total_step,total_step,total,total,total,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun x _ => mix_step h (low_pos k x) (low_le le_rfl)

theorem joint_lower (h : s ≤ q) (p : factor q ≤ factor s) (k : ℕ) :
    joint q s k / factor q ^ k ≤ joint q s (k+1) / factor q ^ (k+1) +
      (2^(q-s)-1)*cost q (factor q) (k+1) := by
  have a := factor_pos q
  have l := (mul_le_mul_of_nonneg_right p (joint_nonneg q s k)).trans (joint_step h k)
  rw [cost,pow_succ]
  field_simp
  linarith only [l]

end
end Descent
end ConjectureLab.Collatz

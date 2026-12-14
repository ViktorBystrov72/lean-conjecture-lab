module

public import ConjectureLab.CollatzMinimumFixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform estimates at the odd clock

The depth-d odd endpoint appears before shortcut time 2d+k
for starts of at most k bits. Its height controls the next
increment of the normalized restored image.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem read_step (r : Read d x t y) :
    orbit grow (d+1) x = 2^t * (3*y+1) := by
  rw [grow_add,r.1,grow_scale]
  have := r.2
  exact congrArg (2^t * ·) (grow_odd (by omega))

theorem four_bound (p : 0 < x) (d : ℕ) : orbit grow d x ≤ 4^d*x := by
  induction d with
  | zero => simp [orbit]
  | succ i ih =>
    obtain ⟨t,y,r⟩ := read_exists p i
    have := r.2
    rw [read_step r,pow_succ',mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_left 4 ih)
    rw [r.1,mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)

theorem read_time (p : 0 < x) (e : x < 2^k) (r : Read d x t y) :
    t < 2*d+k := by
  have := r.2
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add,pow_mul]
  apply (Nat.le_mul_of_pos_right (2^t) (show 0 < y by omega)).trans_lt
  rw [← r.1]
  exact (four_bound p d).trans_lt (Nat.mul_lt_mul_of_pos_left e (by positivity))

theorem level_positive (px : 0 < x) (d : ℕ) : 0 < level d x :=
  (normalized_pos d).trans_le (normalized_le px _)

def factor (y : ℕ) : ℝ := 1+1/(3*(y:ℝ))

theorem factor_gt (p : 0 < y) : 1 < factor y := by
  unfold factor
  exact lt_add_of_pos_right _ (by positivity)

theorem factor_le (p : 0 < y) (h : y ≤ z) : factor z ≤ factor y := by
  unfold factor
  exact add_le_add_right (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by norm_num))) _

theorem level_step (r : Read d x t y) : level (d+1) x = level d x * factor y := by
  have := r.2
  have p : 0 < y := by omega
  rw [level,level,read_step r,r.1,factor]
  push_cast
  rw [pow_succ]
  field_simp

theorem log_step (p : 0 < x) (r : Read d x t y) :
    log (level (d+1) x) = log (level d x) + log (factor y) := by
  rw [level_step r,log_mul (level_positive p _).ne']
  unfold factor
  positivity

theorem log_initial (x : ℕ) : log (level 0 x) = log x := by simp [level,orbit]

end
end Minima
end ConjectureLab.Collatz

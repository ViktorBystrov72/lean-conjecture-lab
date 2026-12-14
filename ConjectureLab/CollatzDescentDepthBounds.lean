module

public import ConjectureLab.CollatzDescentDepth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A two-sided square-root bound for the mean depth

The upper bound follows from the second moment. For the
reverse inequality interpolate the second moment between the
first and third, then use the estimate for the clipping loss.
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

theorem depth_sq (k : ℕ) : (depth k)^2 ≤ second k := by
  let v := depth k
  have h (s : ℝ) (_ : 0 ≤ s) : (2*v)*s ≤ s^2 + v^2 := by
    linarith only [sq_nonneg (s-v)]
  have a := expect_mono h k
  rw [expect_mul,expect_add,expect_const] at a
  change 2*depth k * depth k ≤ second k + (depth k)^2 at a
  linarith only [a]

theorem depth_upper (k : ℕ) : depth k ≤ 3/5 * √k := by
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow,sq_sqrt (by positivity)]
  exact ((depth_sq k).trans (second_bounds k).1).trans (by
    linarith only [mul_le_mul_of_nonneg_left variance_bounds.2 (Nat.cast_nonneg (α := ℝ) k),
      Nat.cast_nonneg (α := ℝ) k])

theorem third_bound (k : ℕ) : third k ≤ 2*k*depth k := by
  induction k with
  | zero => simp [third_zero]
  | succ k ih =>
    have e := depth_mono (show 1 ≤ k+1 by omega)
    rw [depth_one] at e
    have p := depth_nonneg (k+1)
    have h := depth_mono (Nat.le_succ k)
    have b : leftProb*rise^3 ≤ 49/100 * depth (k+1) := by
      have r := pow_le_pow_left₀ rise_pos.le rise_bounds.2 2
      linarith only [mul_le_mul_of_nonneg_left r (mul_pos left_pos rise_pos).le,e]
    have c := mul_le_mul_of_nonneg_right variance_bounds.2 (depth_nonneg k)
    rw [Nat.cast_succ]
    linarith only [third_step k,ih,b,c,h,p,
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]

theorem interpolate_depth (k : ℕ) :
    4*√k*second k ≤ 4*k*depth k + third k := by
  have h (s : ℝ) (p : 0 ≤ s) :
      4*√k*s^2 ≤ (4*(k:ℝ))*s + s^3 := by
    have b := mul_nonneg p (sq_nonneg (s-2*√k))
    linarith only [b,congrArg (fun z : ℝ => s*z) (sq_sqrt (Nat.cast_nonneg (α := ℝ) k))]
  have e := expect_mono h k
  rw [expect_mul,expect_add,expect_mul] at e
  exact e

theorem depth_lower (k : ℕ) : √k ≤ 9*depth k := by
  rcases k.eq_zero_or_pos with rfl|p
  · simp [depth_zero]
  have h : 1 ≤ √(k:ℝ) := one_le_sqrt.mpr (by exact_mod_cast p)
  have r := sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
  have a := mul_le_mul_of_nonneg_left variance_bounds.1 (Nat.cast_nonneg (α := ℝ) k)
  have b := mul_le_mul_of_nonneg_right fall_bounds.2 (depth_nonneg k)
  have c := mul_le_mul_of_nonneg_right h (depth_nonneg k)
  have d : 2/9 * √k*√k ≤ second k + 1/2*√k*depth k := by
    rw [mul_assoc,← sq,r]
    linarith only [a,(second_bounds k).2,b,c]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < k)
  have e := mul_le_mul_of_nonneg_left d (by positivity : (0:ℝ) ≤ √k)
  linarith only [e,interpolate_depth k,third_bound k,
    congrArg (fun z : ℝ => z*√k) r,congrArg (fun z : ℝ => z*depth k) r]

end
end Descent
end ConjectureLab.Collatz

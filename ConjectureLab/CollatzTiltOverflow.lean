module

public import ConjectureLab.CollatzTiltSmall
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlling all transported residuals without bounding the common origin
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

theorem binary_large (h : 2^40 ≤ W) : 512*(W:ℝ)^3 ≤ 2^W := by
  have p : (2:ℝ)^40 ≤ W := by exact_mod_cast h
  refine (polynomial (Y := W/2) h (by positivity) (by nlinarith only [p])).trans ?_
  have b : exp ((W:ℝ)/2) ≤ exp ((W:ℝ)*log 2) := by
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) W)]
  rwa [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)] at b

theorem root_product (h : 2^40 ≤ W) :
    512*(W:ℝ)^3 * (√(2^W:ℝ)+100) ≤ 2^(3*W) := by
  have t : (2:ℝ)^7 ≤ 2^W := pow_le_pow_right₀ (by norm_num) (by omega)
  have l : √(2^W:ℝ) ≤ 2^W := (sqrt_le_left (by positivity)).mpr (by nlinarith only [t])
  rw [Nat.mul_comm 3 W, pow_mul]
  refine (mul_le_mul (binary_large h) (show √(2^W:ℝ)+100 ≤ (2^W)^2 by
    nlinarith only [l,t]) (by positivity) (by positivity)).trans_eq ?_
  ring

def overflow (ξ : ℝ) (P : Row) (t V z : ℕ) :=
  mark (2^V < residual (centre ξ t z) (branch t z P))

variable {J U : ℕ} {P : Row} {ξ : ℝ}

theorem Ready.overflow_small (h : Ready J U W) (g : Inside a W ξ P) (R : Row) (t : ℕ) :
    512*(W:ℝ)^3 * digits h.bias t R (overflow ξ P t (wider J W)) ≤ 1 := by
  have e : (2:ℝ)^(3*W) * digits h.bias t R (overflow ξ P t (wider J W)) ≤ √(2^W:ℝ)+100 := by
    rw [← Mass.scale]
    refine le_trans ?_ ((root_est h.bias R g.start t).trans
      (add_le_add_left (sqrt_le_sqrt g.stop) _))
    apply (digits h.bias t R).mono
    intro z
    rw [overflow,root]
    by_cases f : 2^wider J W < residual (centre ξ t z) (branch t z P)
    · rw [yes f,mul_one]
      apply (le_sqrt (by positivity) (rest_nonneg g.start t z)).mpr
      rw [← pow_mul]
      exact (pow_le_pow_right₀ (by norm_num) (by have := h.wide; omega)).trans f.le
    rw [no f,mul_zero]
    exact sqrt_nonneg _
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<2^(3*W))).mp
  rw [mul_one,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left e (by positivity)).trans (root_product h.wbig)

end
end ConjectureLab.Collatz.Tilt

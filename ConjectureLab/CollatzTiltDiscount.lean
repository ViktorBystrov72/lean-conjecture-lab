module

public import ConjectureLab.CollatzTiltOverflow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential decay from the initial separation of the reference
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

variable {P : Row} {ξ : ℝ} {J U : ℕ}

theorem Inside.ratio_start (g : Inside a W ξ P) (θ : Bias) :
    ratio θ ⟨P,reference a W ξ⟩ ≤ exp (300*W*θ.η) := by
  simp only [ratio,reference,pow_add]
  apply (div_le_iff₀ (pow_pos (radix_pos θ) _)).mpr
  rw [mul_comm]
  refine mul_le_mul ?_ (pow_le_pow_right₀ (radix_gt θ).le g.lo)
    (pow_pos (radix_pos θ) _).le (exp_pos _).le
  have h := pow_le_pow_left₀ (radix_pos θ).le (radix_upper θ) (300*W)
  rw [← exp_nat_mul] at h
  push_cast at h
  exact h

namespace Ready

variable (h : Ready J U W)

theorem unroll (t : ℕ) :
    (1-h.scale.rate/8)^t ≤ exp (t * (-(h.scale.rate/8))) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (rate_factor _) (by linarith only [add_one_le_exp (-(h.scale.rate/8))]) _

theorem free_decay (g : Inside a W ξ P) :
    (1-h.scale.rate/8)^duration J U W * (2*ratio h.bias ⟨P,reference a W ξ⟩) ≤
      2*exp (-(W*h.bias.η)) := by
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  refine (mul_le_mul (h.unroll _) (g.ratio_start h.bias) (ratio_pos _ _).le
    (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp,mul_neg,h.ratio_cost]
  have v : (1000000:ℝ) ≤ J := by exact_mod_cast h.big
  have e : 0 ≤ (W:ℝ)*h.bias.η := mul_nonneg (Nat.cast_nonneg _) h.bias.pos.le
  linarith only [mul_le_mul_of_nonneg_left v e,e]

theorem paid (g : Inside a W ξ P) :
    32*U*((1-h.scale.rate/8)^duration J U W * (2*ratio h.bias ⟨P,reference a W ξ⟩)) ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_left (h.free_decay g) (by positivity)) ?_
  rw [← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) h.tail_small
  have u : (U:ℝ) ≤ (W:ℝ)^3 := by
    exact_mod_cast h.below.trans (Nat.le_self_pow (by decide) _)
  linarith only [u,Nat.cast_nonneg (α := ℝ) U]

end Ready

end
end ConjectureLab.Collatz.Tilt

module

public import ConjectureLab.CollatzTiltResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform square-root estimate for every row with the same reference
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

variable (θ : Bias) (R : Row) {P : Row} {ξ : ℝ}

theorem factor_mix (P : Row) :
    mix θ R (factor (parity P 0)) (factor (parity P 1)) ≤ 99/100 := by
  have e : factor (parity P 0) + factor (parity P 1) = 194/100 := by
    unfold factor
    have := parity_sum P
    split_ifs <;> first | omega | norm_num
  refine (mix_le θ R (factor_pos _) (factor_pos _)).trans ?_
  rw [e]
  linarith only [θ.small]

def root (ξ : ℝ) (P : Row) (t z : ℕ) :=
  √(residual (centre ξ t z) (branch t z P))

theorem root_mix (p : 0 ≤ residual ξ P) :
    mix θ R (root ξ P 1 0) (root ξ P 1 1) ≤ 99/100*√(residual ξ P)+1 := by
  have e := mix_mono θ R (rest_root p 0) (rest_root p 1)
  rw [mix_plus,mix_same,mul_comm (factor _),mul_comm (factor _),mix_scale] at e
  exact e.trans (by rw [mul_comm (99/100:ℝ)]; gcongr; exact factor_mix θ R P)

theorem digit_split (f : ℕ → ℝ) (t : ℕ) :
    digits θ (t+1) R f = mix θ R
      (digits θ t (branch 1 0 R) (fun z => f (2^1*z+0)))
      (digits θ t (branch 1 1 R) (fun z => f (2^1*z+1))) := by
  simpa only [pow_one,add_zero] using digits_succ θ R t f

theorem root_succ (ξ : ℝ) (P : Row) (t z i : ℕ) :
    root ξ P (t+1) (2^1*z+i) = root (centre ξ 1 i) (branch 1 i P) t z := by
  rw [root,root,Nat.add_comm t,branch_add,Nat.add_comm 1 t,pow_one,centre_next]

theorem root_decay (p : 0 ≤ residual ξ P) (t : ℕ) :
    digits θ t R (root ξ P t) ≤ (99/100:ℝ)^t*(√(residual ξ P)-100) + 100 := by
  induction t generalizing P R ξ with
  | zero => rw [digits_zero,root,rest_start,pow_zero]; linarith
  | succ t ih =>
    have l (i : ℕ) : 0 ≤ residual (centre ξ 1 i) (branch 1 i P) := by
      apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<2)
      rw [rest_step]
      positivity
    rw [digit_split]
    simp_rw [root_succ]
    refine (mix_mono θ R (ih _ (l 0)) (ih _ (l 1))).trans ?_
    rw [mix_plus,mix_same,mix_scale]
    simp only [sub_eq_add_neg,mix_plus,mix_same]
    have h := root_mix θ R p
    unfold root at h
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (99/100:ℝ)^t)]

theorem root_est (p : 0 ≤ residual ξ P) (t : ℕ) :
    digits θ t R (root ξ P t) ≤ √(residual ξ P) + 100 := by
  refine (root_decay θ R p t).trans ?_
  have h : (99/100:ℝ)^t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right h (sqrt_nonneg (residual ξ P)),
    show 0 ≤ (99/100:ℝ)^t by positivity]

end
end ConjectureLab.Collatz.Tilt

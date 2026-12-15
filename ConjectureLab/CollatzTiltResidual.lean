module

public import ConjectureLab.CollatzTiltBand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transporting the common origin through the next binary digits
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

theorem centre_zero (ξ : ℝ) : centre ξ 0 0 = ξ := by simp [centre]

theorem centre_next (ξ : ℝ) (t z i : ℕ) :
    centre ξ (t+1) (2*z+i) = centre (centre ξ 1 i) t z := by
  unfold centre
  push_cast
  rw [pow_succ]
  ring

theorem centre_nonneg {ξ : ℝ} (p : 0 ≤ ξ) (t z : ℕ) : 0 ≤ centre ξ t z := by
  unfold centre
  positivity

theorem rest_step (P : Row) (ξ : ℝ) (i : ℕ) :
    2*residual (centre ξ 1 i) (branch 1 i P) =
      3^parity P i * residual ξ P + parity P i := by
  have e := step_cast (3^P.1*i+P.2)
  change 2*((shortcut _:ℕ):ℝ) = 3^parity P i * ((3^P.1*i+P.2:ℕ):ℝ) + parity P i at e
  push_cast at e
  rw [branch_step,residual,residual,centre]
  simp only [pow_add,pow_one]
  linarith only [e]

theorem rest_start (P : Row) (ξ : ℝ) :
    residual (centre ξ 0 0) (branch 0 0 P) = residual ξ P := by
  simp [centre_zero,branch,label,orbit,oddSteps]

theorem rest_nonneg {P : Row} {ξ : ℝ} (p : 0 ≤ residual ξ P) (t z : ℕ) :
    0 ≤ residual (centre ξ t z) (branch t z P) := by
  induction t generalizing P ξ z with
  | zero =>
    rw [branch,label,oddSteps]
    simp only [orbit,add_zero,residual,centre,pow_zero,div_one]
    push_cast
    unfold residual at p
    linarith only [p]
  | succ t ih =>
    have e : z = 2^1*(z/2)+z%2 := (Nat.div_add_mod z 2).symm
    rw [e,show t+1=1+t by omega,branch_add,add_comm 1 t,pow_one,centre_next]
    apply ih
    apply nonneg_of_mul_nonneg_right _ (by norm_num : (0:ℝ)<2)
    rw [rest_step]
    positivity

theorem rest_root {P : Row} {ξ : ℝ} (p : 0 ≤ residual ξ P) (i : ℕ) :
    √(residual (centre ξ 1 i) (branch 1 i P)) ≤
      factor (parity P i)*√(residual ξ P)+1 := by
  have w : (3:ℝ)^parity P i ≤ 2*factor (parity P i)^2 := factor_sq _
  have h := mul_le_mul_of_nonneg_right w p
  have q := mul_nonneg (factor_pos (parity P i)) (sqrt_nonneg (residual ξ P))
  have e : (parity P i:ℝ) ≤ 1 := by exact_mod_cast parity_le P i
  apply (sqrt_le_left (by linarith only [q])).mpr
  rw [add_sq,mul_pow,sq_sqrt p]
  linarith only [h,e,q,rest_step P ξ i]

end
end ConjectureLab.Collatz.Tilt

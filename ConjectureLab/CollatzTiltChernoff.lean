module

public import ConjectureLab.CollatzTiltMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common deviation estimate for all odd and even counts
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

variable (θ : Bias)

theorem radix_lower : exp (θ.η/2) ≤ radix θ := by
  apply (mul_le_mul_iff_left₀ (exp_pos (-(θ.η/2)))).mp
  rw [← exp_add,add_neg_cancel,exp_zero]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (radix_pos θ).le)
  unfold radix
  linarith only [bias_square θ]

theorem radix_upper : radix θ ≤ exp θ.η := by
  rw [radix,add_comm]
  exact add_one_le_exp _

theorem growth_bound (t B : ℕ) :
    growth θ ^ t ≤ radix θ^(t+8*B) * exp (2*t*θ.η^2-4*B*θ.η) := by
  rw [growth,mul_pow,pow_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_pos (radix_pos θ) _).le
  have h : (1+2*θ.η^2)^t ≤ exp (t*(2*θ.η^2)) := by
    rw [exp_nat_mul,add_comm]
    exact pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
  have e : exp (((8*B:ℕ):ℝ)*(θ.η/2)) ≤ radix θ^(8*B) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (radix_lower θ) _
  refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_right e (exp_pos _).le))
  rw [← exp_add,exp_le_exp]
  push_cast
  exact le_of_eq (by ring)

def deviates (t B : ℕ) (o : Bool) (P : Row) (z : ℕ) :=
  mark (t+8*B ≤ 2*tally o P t z)

theorem count_tail (R P : Row) (t B : ℕ) (o : Bool) :
    digits θ t R (deviates t B o P) ≤ exp (2*t*θ.η^2-4*B*θ.η) := by
  apply (mul_le_mul_iff_right₀ (pow_pos (radix_pos θ) (t+8*B))).mp
  rw [← Mass.scale]
  refine le_trans ?_ ((count_moment θ R o P t).trans (growth_bound θ t B))
  apply (digits θ t R).mono
  intro z
  rw [moment,deviates]
  by_cases h : t+8*B ≤ 2*tally o P t z
  · rw [yes h,mul_one]
    exact pow_le_pow_right₀ (radix_gt θ).le h
  rw [no h,mul_zero]
  exact (pow_pos (radix_pos θ) _).le

end
end ConjectureLab.Collatz.Tilt

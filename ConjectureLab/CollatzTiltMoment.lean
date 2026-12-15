module

public import ConjectureLab.CollatzTiltCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exponential moment bound valid with any common reference
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

variable (θ : Bias) (R : Row)

def growth := radix θ * (1+2*θ.η^2)

theorem growth_pos : 0 < growth θ := mul_pos (radix_pos θ) (by positivity)

theorem one_bit {v w : ℝ} (h : v+w=1) (l : v ≤ (1+θ.η)/2) :
    v*radix θ^2+w ≤ growth θ := by
  have g : 0 ≤ radix θ^2-1 := sub_nonneg.mpr (one_le_pow₀ (radix_gt θ).le)
  have e := mul_le_mul_of_nonneg_right l g
  unfold growth radix at *
  linarith only [h,e,sq_nonneg θ.η,pow_pos θ.pos 3]

theorem bit_moment (o : Bool) (P : Row) :
    mix θ R (radix θ^(2*tally o P 1 0)) (radix θ^(2*tally o P 1 1)) ≤ growth θ := by
  have e := tally_sum o P
  by_cases h : tally o P 1 0 = 1
  · rw [h,show tally o P 1 1 = 0 by omega,mul_one,mul_zero,pow_zero,mix,mul_one]
    exact one_bit θ (vote_sum θ R) (vote_bounds θ R 0).2
  rw [show tally o P 1 0 = 0 by omega,show tally o P 1 1 = 1 by omega,mul_one,mul_zero,
    pow_zero,mix,mul_one,add_comm]
  exact one_bit θ ((add_comm _ _).trans (vote_sum θ R)) (vote_bounds θ R 1).2

def moment (o : Bool) (P : Row) (t z : ℕ) := radix θ^(2*tally o P t z)

theorem moment_step (o : Bool) (P : Row) (t i : ℕ) :
    digits θ t (branch 1 i R) (fun z => moment θ o P (t+1) (2^1*z+i)) =
      radix θ^(2*tally o P 1 i) * digits θ t (branch 1 i R) (moment θ o (branch 1 i P) t) := by
  simp only [moment,tally_succ,mul_add,pow_add,Mass.scale]
  rfl

theorem count_moment (o : Bool) (P : Row) (t : ℕ) :
    digits θ t R (moment θ o P t) ≤ growth θ ^ t := by
  induction t generalizing R P with
  | zero => simp [digits_zero,moment,tally_start]
  | succ t ih =>
    rw [digit_split,moment_step,moment_step,pow_succ]
    have h (i : ℕ) := mul_le_mul_of_nonneg_left (ih (branch 1 i R) (branch 1 i P))
      (pow_pos (radix_pos θ) (2*tally o P 1 i)).le
    refine (mix_mono θ R (h 0) (h 1)).trans ?_
    rw [mul_comm _ (growth θ^t),mul_comm _ (growth θ^t),mix_scale]
    exact mul_le_mul_of_nonneg_left (bit_moment θ R o P) (pow_pos (growth_pos θ) t).le

end
end ConjectureLab.Collatz.Tilt

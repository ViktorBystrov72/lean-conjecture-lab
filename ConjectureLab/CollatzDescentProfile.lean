module

public import ConjectureLab.CollatzDescentDepthBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An exponential test function of the depth

On an unrestricted step the test function grows by a factor
5/(2ρ). Reflection lowers its value exactly on the branch
that would have made the depth negative.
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

def profile (v : ℝ) := exp ((2-critical)*(-v))

theorem profile_pos (v : ℝ) : 0 < profile v := exp_pos _

theorem expect_profile (k : ℕ) : expect k profile = mixed critical k := by
  unfold expect mixed joint total
  apply congrArg (fun y : ℝ => y/rate^k)
  refine sum_congr rfl fun x _ => ?_
  change slope k x ^ critical * profile (-log (low k x)) =
    slope k x ^ critical * low k x ^ ((2:ℝ)-critical)
  rw [profile,neg_neg,rpow_def_of_pos (low_pos k x),mul_comm (2-critical)]

theorem profile_shift (p : 0 < r) (v : ℝ) :
    r^critical * profile (v-log r) = r^2 * profile v := by
  rw [profile,profile,rpow_def_of_pos p,← exp_add,← exp_log p]
  rw [log_exp,← exp_nat_mul,← exp_add]
  congr 1
  push_cast
  ring

theorem profile_free (v : ℝ) :
    leftProb * profile (v+rise) + rightProb * profile (v-fall) =
      5/(2*rate) * profile v := by
  have e : v+rise = v-log (1/2) := by
    rw [log_div one_ne_zero (by norm_num),log_one,rise]
    ring
  rw [leftProb,rightProb,e,fall,div_mul_eq_mul_div,div_mul_eq_mul_div,profile_shift (by norm_num),
    profile_shift (by norm_num)]
  ring

theorem profile_mark (h : 0 ≤ v) : overshoot v ≤ 1/2 * profile v := by
  have a : 1-2*v ≤ profile v := by
    unfold profile
    linarith only [mul_nonneg critical_pos.le h,add_one_le_exp ((2-critical)*(-v))]
  have b : max 0 (fall-v) ≤ 1/2 * profile v :=
    max_le (by have := profile_pos v; positivity) (by linarith only [a,fall_bounds.2])
  exact (mul_le_of_le_one_left (le_max_left _ _) (by linarith only [probs,left_pos] :
    rightProb ≤ 1)).trans b

theorem exp_error (p : 0 ≤ v) (b : v ≤ fall) : exp v - 1 ≤ 3/2*v := by
  have a : exp v ≤ 3/2 := (exp_le_exp.mpr b).trans_eq (exp_log (by norm_num))
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-v)) (exp_pos v).le
  rw [← exp_add,neg_add_cancel,exp_zero] at h
  linarith only [h,mul_le_mul_of_nonneg_right a p]

theorem profile_error (p : 0 ≤ v) (b : v ≤ fall) : profile (-v) - 1 ≤ 15/4*v := by
  have a : profile (-v) ≤ (exp v)^2 := by
    rw [profile,neg_neg,sq,← exp_add]
    exact exp_le_exp.mpr (by linarith only [mul_nonneg critical_pos.le p])
  have e : exp v ≤ 3/2 := (exp_le_exp.mpr b).trans_eq (exp_log (by norm_num))
  have h : 1 ≤ exp v := one_le_exp_iff.mpr p
  linarith only [a,exp_error p b,mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr h)]

end
end Descent
end ConjectureLab.Collatz

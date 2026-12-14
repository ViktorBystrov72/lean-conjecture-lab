module

public import ConjectureLab.CollatzDescentMixed
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Critical weights and logarithmic increments

Give a word with terminal slope w the weight w^θ / ρ^k.
These weights sum to one. Before reflection at zero the
two increments of minus the logarithm have mean zero.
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

def rise : ℝ := log 2
def fall : ℝ := log (3/2)
def leftProb : ℝ := (1/2:ℝ)^critical / rate
def rightProb : ℝ := (3/2:ℝ)^critical / rate

theorem left_pos : 0 < leftProb := div_pos (by positivity) rate_pos

theorem right_pos : 0 < rightProb := div_pos (by positivity) rate_pos

theorem probs : leftProb + rightProb = 1 := by
  rw [leftProb,rightProb,← add_div]
  exact div_self rate_pos.ne'

theorem centered : leftProb * rise = rightProb * fall := by
  have a := drift_zero
  rw [drift,log_div one_ne_zero (by norm_num),log_one] at a
  rw [leftProb,rightProb,div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact congrArg (fun x : ℝ => x/rate) (by unfold rise fall; linarith only [a])

theorem rise_bounds : 2/3 ≤ rise ∧ rise ≤ 7/10 := by
  unfold rise
  constructor <;> linarith only [log_two_gt_d9,log_two_lt_d9]

theorem fall_bounds : 1/3 ≤ fall ∧ fall ≤ 1/2 := by
  have e := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (3/2)⁻¹)
  rw [log_inv] at e
  unfold fall
  constructor <;> linarith only [e,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)]

theorem rise_pos : 0 < rise := log_pos (by norm_num)
theorem fall_pos : 0 < fall := log_pos (by norm_num)

theorem variance : leftProb * rise^2 + rightProb * fall^2 = rise*fall := by
  linarith only [congrArg (fun z : ℝ => z*(rise-fall)) centered,
    congrArg (fun z : ℝ => z*rise*fall) probs]

theorem variance_bounds : 2/9 ≤ rise*fall ∧ rise*fall ≤ 7/20 := by
  constructor
  · exact le_trans (by norm_num : (2:ℝ)/9 ≤ 2/3*(1/3))
      (mul_le_mul rise_bounds.1 fall_bounds.1 (by norm_num) rise_pos.le)
  exact le_trans (mul_le_mul rise_bounds.2 fall_bounds.2 fall_pos.le (by norm_num)) (by norm_num)

theorem rate_rational : rate < 31/16 := by
  by_contra! e
  linarith only [rate_pow,pow_le_pow_left₀ (by norm_num) e 20]

end
end Descent
end ConjectureLab.Collatz

module

public import ConjectureLab.CollatzDescentTangent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The size of the growth factor

The exponent for binary intervals is the logarithm to base
two of the minimum growth factor. Evaluating the factor at
one half gives a rational certificate for a strict upper bound.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

open Real

def rate : ℝ := factor critical

def exponent : ℝ := log rate / log 2

theorem rate_gt : 1 < rate :=
  lt_add_of_pos_of_lt (by positivity : (0:ℝ)<(1/2:ℝ)^critical)
    (one_lt_rpow (by norm_num : (1:ℝ)<3/2) critical_pos)

theorem rate_pos : 0 < rate := factor_pos _

theorem rate_pow : rate^20 < 2^19 := by
  have f (r : ℝ) (h : 0 ≤ r) : (r^(1/2:ℝ))^2 = r := by
    rw [← rpow_mul_natCast h,show (1/2:ℝ)*(↑(2:ℕ)) = 1 by norm_num,rpow_one]
  have a : (1/2:ℝ)^(1/2:ℝ) ≤ 70711/100000 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num)
    rw [f _ (by norm_num)]
    norm_num
  have b : (3/2:ℝ)^(1/2:ℝ) ≤ 122475/100000 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num)
    rw [f _ (by norm_num)]
    norm_num
  exact lt_of_le_of_lt (pow_le_pow_left₀ rate_pos.le
    ((factor_min (1/2)).trans (add_le_add a b)) 20) (by norm_num)

theorem rate_lt : rate < 2 := by
  by_contra! h
  linarith only [rate_pow,pow_le_pow_left₀ (by norm_num) h 20]

theorem exponent_pos : 0 < exponent := div_pos (log_pos rate_gt) (log_pos (by norm_num))

theorem exponent_lt : exponent < 19/20 := by
  have h := log_lt_log (pow_pos rate_pos 20) rate_pow
  rw [log_pow,log_pow] at h
  norm_num at h
  rw [exponent,div_lt_iff₀ (log_pos (by norm_num))]
  linarith only [h]

theorem base_eq : (2:ℝ)^exponent = rate := by
  apply log_injOn_pos (rpow_pos_of_pos (by norm_num) _) rate_pos
  rw [log_rpow (by norm_num),exponent,div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne']

theorem critical_cost (h : critical < q) : Summable (cost q rate) :=
  cost_at critical_pos.le h rate_lt

theorem critical_bound (h : critical < q) :
    ∑' k, cost q rate k ≤ (1-fee q critical)/charge q critical :=
  cost_total critical_pos.le h rate_lt

end
end Descent
end ConjectureLab.Collatz

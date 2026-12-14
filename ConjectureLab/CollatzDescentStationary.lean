module

public import ConjectureLab.CollatzDescentDivergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The critical exponent of the binary moment

The two terms of the growth factor balance after weighting
by their logarithmic increments. Solve this equation exactly
and locate its root in the open unit interval.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

open Real

def odds : ℝ := log 2 / log (3/2)

def critical : ℝ := log odds / log 3

theorem odds_gt : 1 < odds := by
  apply (one_lt_div (log_pos (by norm_num : (1:ℝ) < 3/2))).mpr
  exact log_lt_log (by norm_num) (by norm_num)

theorem odds_lt : odds < 3 := by
  have h := log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < (3/2)^3)
  rw [log_pow] at h
  exact (div_lt_iff₀ (log_pos (by norm_num))).mpr (by simpa using h)

theorem critical_pos : 0 < critical := div_pos (log_pos odds_gt) (log_pos (by norm_num))

theorem critical_lt : critical < 1 := by
  apply (div_lt_one (log_pos (by norm_num : (1:ℝ)<3))).mpr
  exact log_lt_log (zero_lt_one.trans odds_gt) odds_lt

theorem critical_pow : (3:ℝ)^critical = odds := by
  apply log_injOn_pos (by exact rpow_pos_of_pos (by norm_num) _) (zero_lt_one.trans odds_gt)
  rw [log_rpow (by norm_num),critical,div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<3)).ne']

def drift (s : ℝ) := (1/2:ℝ)^s * log (1/2) + (3/2:ℝ)^s * log (3/2)

theorem drift_eq (s : ℝ) :
    drift s = (1/2:ℝ)^s * (3^s - odds) * log (3/2) := by
  have p : log (3/2) ≠ 0 := (log_pos (by norm_num : (1:ℝ)<3/2)).ne'
  have e : (3/2:ℝ)^s = (1/2:ℝ)^s * 3^s := by
    rw [← mul_rpow (by norm_num) (by norm_num),show (1/2:ℝ)*3 = 3/2 by norm_num]
  rw [drift,log_div one_ne_zero (by norm_num),log_one,e,odds]
  field_simp
  ring

theorem drift_zero : drift critical = 0 := by rw [drift_eq,critical_pow]; ring

theorem drift_nonpos (h : q ≤ critical) : drift q ≤ 0 := by
  rw [drift_eq,← critical_pow]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (by positivity) (sub_nonpos.mpr (rpow_le_rpow_of_exponent_le (by norm_num) h)))
    (log_pos (by norm_num)).le

end
end Descent
end ConjectureLab.Collatz

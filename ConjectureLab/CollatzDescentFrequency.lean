module

public import ConjectureLab.CollatzDescentEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The binary entropy at the neutral odd frequency

The limiting frequency p solves 3^p = 2. Its binary entropy
is exactly the exponent obtained by minimizing the growth factor.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

open Real

def frequency : ℝ := log 2 / log 3

theorem frequency_pos : 0 < frequency := div_pos (log_pos (by norm_num)) (log_pos (by norm_num))

theorem frequency_lt : frequency < 1 :=
  (div_lt_one (log_pos (by norm_num))).mpr (log_lt_log (by norm_num) (by norm_num))

theorem frequency_pow : (3:ℝ)^frequency = 2 := by
  apply log_injOn_pos (rpow_pos_of_pos (by norm_num) _) (by norm_num : (0:ℝ) < 2)
  rw [log_rpow (by norm_num),frequency,div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<3)).ne']

theorem odds_eq : odds = frequency / (1-frequency) := by
  have h := (log_pos (by norm_num : (1:ℝ) < 3)).ne'
  have b : 0 < log 3 - log 2 := sub_pos.mpr (log_lt_log (by norm_num) (by norm_num))
  rw [odds,log_div (by norm_num) (by norm_num),frequency,← div_self h]
  field_simp

theorem exponent_entropy :
    exponent = -(frequency*log frequency + (1-frequency)*log (1-frequency)) / log 2 := by
  have p := frequency_pos
  have b := sub_pos.mpr frequency_lt
  have f : 1 + odds = 1 / (1-frequency) := by
    rw [odds_eq]
    field_simp
    ring
  have g : critical*log 2 = frequency*log odds := by
    rw [critical,frequency]
    ring
  rw [exponent,rate,factor_eq,critical_pow,f,log_div (by positivity) (by positivity),
    log_rpow (by norm_num),g,odds_eq,log_div one_ne_zero b.ne',log_one,log_div p.ne' b.ne']
  ring

end
end Descent
end ConjectureLab.Collatz

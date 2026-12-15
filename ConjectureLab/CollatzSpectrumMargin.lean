module

public import ConjectureLab.CollatzSpectrumJump
public import ConjectureLab.CollatzRoundRange
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The gain from increasing the cutoff by one fifth
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open Real

theorem verified_floor : Floor 3145728 := fun _ p m =>
  Rounding.misses (t := 0) p m

theorem log_margin :
    (1720600:ℝ)*log (9437185/9437184) < log ((2*3/5)/(4718592/4718591)) := by
  conv_rhs =>
    rw [log_div (by norm_num) (by norm_num),log_div (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
  linarith only [log_two_gt_d9,log_three_gt_d9,log_five_lt_d9,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9437185/9437184),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4718592/4718591)]

theorem margin (l : 3145728 ≤ n) (h : d ≤ 1720600) :
    (3*3145728+1)^d*n < (3*3145728)^d*(n+n/5) := by
  have a : (9437185/9437184:ℝ)^d < (2*3/5)/(4718592/4718591) := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show (d:ℝ) ≤ 1720600 by exact_mod_cast h) (log_nonneg (by norm_num))) log_margin
  rw [div_pow,div_lt_iff₀ (by positivity)] at a
  have b : ((2*3/5:ℝ)/(4718592/4718591))*n ≤ ((n+n/5:ℕ):ℝ) := by
    have g : 6*4718591*n ≤ 5*4718592*(n+n/5) := by omega
    have r : 6*4718591*(n:ℝ) ≤ 5*4718592*((n+n/5:ℕ):ℝ) := by exact_mod_cast g
    linarith only [r]
  have t : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have c : (9437185:ℝ)^d*n < 9437184^d*((n+n/5:ℕ):ℝ) := by
    linarith only [mul_lt_mul_of_pos_right a t,
      mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ 9437184^d)]
  change 9437185^d*n < 9437184^d*(n+n/5)
  exact_mod_cast c

end
end ConjectureLab.Collatz.Spectrum

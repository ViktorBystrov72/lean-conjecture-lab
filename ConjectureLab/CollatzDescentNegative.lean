module

public import ConjectureLab.CollatzDescentCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Negative powers of the minimum

The terminal moment is a lower bound in this range. For the
upper bound, extend a path by one step and include the new
terminal moment even if the minimum is unchanged.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

open Real

theorem factor_neg (h : q < 0) : 2 < factor q := by
  have a : drift 0 < 0 := by
    rw [drift_eq,rpow_zero,rpow_zero]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr odds_gt))
      (log_pos (by norm_num))
  have b : factor 0 = 2 := by norm_num [factor]
  linarith only [factor_line q 0,b,mul_pos_of_neg_of_neg h a]

theorem negative_floor (h : q ≤ 0) (k : ℕ) : factor q ^ k ≤ mass q k := by
  rw [← free_total,mass]
  exact total_mono (fun _ _ a b => rpow_le_rpow_of_nonpos a b h) k

theorem low_extra (k x : ℕ) (q : ℝ) :
    (low (k+1) x)^q ≤ (low k x)^q + (Peaks.slope (k+1) x)^q := by
  rw [low_succ]
  rcases le_total (low k x) (Peaks.slope (k+1) x) with b|b
  · rw [min_eq_left b]
    exact le_add_of_nonneg_right (rpow_nonneg (slope_pos _ _).le _)
  rw [min_eq_right b]
  exact le_add_of_nonneg_left (rpow_nonneg (low_pos _ _).le _)

theorem mass_extra (q : ℝ) (k : ℕ) :
    mass q (k+1) ≤ 2*mass q k + factor q ^ (k+1) := by
  have a : ∑ x ∈ range (2^(k+1)), (low k x)^q = 2*mass q k := by
    rw [pow_succ,mul_two,sum_range_add,two_mul,mass,total]
    have e (x : ℕ) : low k (2^k+x) = low k x := by simpa using low_lift k x 1
    simp only [e]
  rw [← a,← free_total,mass,total,total,← sum_add_distrib]
  exact sum_le_sum fun x _ => low_extra k x q

theorem negative_bound (h : q < 0) (k : ℕ) :
    mass q k ≤ factor q / (factor q-2) * factor q ^ k := by
  have a := factor_neg h
  have b := sub_pos.mpr a
  induction k with
  | zero =>
    rw [mass,total_zero,one_rpow,pow_zero,mul_one,le_div_iff₀ b]
    linarith
  | succ k ih =>
    refine (mass_extra q k).trans ?_
    rw [pow_succ]
    rw [div_mul_eq_mul_div,le_div_iff₀ b] at ih ⊢
    linarith only [ih]

theorem negative_above (h : q < 0) (l : factor q < L) : Summable (cost q L) := by
  have a := factor_pos q
  have b := a.trans l
  have f := summable_geometric_of_lt_one (div_nonneg a.le b.le) ((div_lt_one b).mpr l)
  refine Summable.of_nonneg_of_le (fun k => (cost_pos b _ _).le) ?_
    (f.mul_left (factor q / (factor q-2)))
  intro k
  rw [div_pow,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (negative_bound h k) (by positivity)

theorem negative_diverges (h : q ≤ 0) : ¬ Summable (cost q (factor q)) := by
  intro d
  have t := Summable.of_nonneg_of_le (fun _ => zero_le_one) (fun k => ?_) d
  · exact one_ne_zero ((summable_const_iff _).mp t)
  rw [cost,le_div_iff₀ (pow_pos (factor_pos _) _),one_mul]
  exact negative_floor h k

end
end Descent
end ConjectureLab.Collatz

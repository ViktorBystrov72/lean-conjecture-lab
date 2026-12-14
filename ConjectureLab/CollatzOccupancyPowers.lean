module

public import ConjectureLab.CollatzDescentCutoffTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Strict growth away from the stationary exponent

Use two small tilts on opposite sides of the minimum.
Their separation will allow a polynomial loss in counting
words with a low but positive barrier.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Occupancy

noncomputable section

open Finset Filter Descent Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}

theorem strict_line (h : s ≠ critical) :
    (3/2:ℝ)^critical + (s-critical)*((3/2:ℝ)^critical * log (3/2)) < (3/2:ℝ)^s := by
  have p : (0:ℝ) < 3/2 := by norm_num
  have e : (3/2:ℝ)^critical * (3/2:ℝ)^(s-critical) = (3/2:ℝ)^s := by
    rw [← rpow_add p,add_sub_cancel]
  have a := add_one_lt_exp (mul_ne_zero (log_pos (by norm_num : (1:ℝ) < 3/2)).ne'
    (sub_ne_zero.mpr h))
  refine lt_of_lt_of_eq ?_ e
  rw [rpow_def_of_pos p (s-critical)]
  linarith only [mul_lt_mul_of_pos_left a (rpow_pos_of_pos p critical)]

theorem factor_strict (h : s ≠ critical) : rate < factor s := by
  have a := power_line (by norm_num : (0:ℝ) < 1/2) s critical
  have b := congrArg (fun x : ℝ => (s-critical)*x) drift_zero
  dsimp only [drift] at b
  unfold rate factor
  linarith only [a,b,strict_line h]

def above := critical + critical/16
def below := critical - critical/16

theorem above_gt : critical < above := by unfold above; linarith only [critical_pos]
theorem above_le : above ≤ 2*critical := by unfold above; linarith only [critical_pos]
theorem above_two : above ≤ 2 := by linarith only [above_le,critical_lt]
theorem below_lt : below < critical := by unfold below; linarith only [critical_pos]
theorem below_pos : 0 < below := by unfold below; linarith only [critical_pos]

def moment (q s : ℝ) (k : ℕ) := joint q s k / rate^k

theorem moment_nonneg (q s : ℝ) (k : ℕ) : 0 ≤ moment q s k :=
  div_nonneg (joint_nonneg _ _ _) (pow_nonneg rate_pos.le _)

theorem decrease (h : critical ≤ q) (k : ℕ) :
    joint q critical (k+1) ≤ rate * joint q critical k := by
  rw [joint,total_step,joint,total,total,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have a := Peaks.slope_pos k x
  have b := low_pos k x
  rw [rate,← mix_free a.le,children]
  have g (t : ℝ) (p : 0 < t) : mix q critical t (min (low k x) t) ≤ mix q critical t (low k x) :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow (le_min b.le p.le) (min_le_left _ _)
      (sub_nonneg.mpr h)) (by positivity)
  exact add_le_add (g _ (by positivity)) (g _ (by positivity))

end
end Occupancy
end ConjectureLab.Collatz

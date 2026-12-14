module

public import ConjectureLab.CollatzDescentLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The reflected walk of the logarithmic minimum

Averaging over all words allows the next letter to be placed
at the beginning. For d = −log m the two updates are d + log 2
and max(0, d − log(3/2)). Only complete blocks are used here.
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

def expect (k : ℕ) (f : ℝ → ℝ) :=
  total k (fun w m => w^critical * f (-log m)) / rate^k

def update (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  leftProb * f (v+rise) + rightProb * f (max 0 (v-fall))

variable {f g : ℝ → ℝ}

theorem expect_zero (f : ℝ → ℝ) : expect 0 f = f 0 := by simp [expect,total_zero]

theorem expect_const (k : ℕ) (c : ℝ) : expect k (fun _ => c) = c := by
  have a := rate_pos
  rw [expect,total,← sum_mul]
  change total k (fun w _ => w^critical) * c / rate^k = c
  rw [free_total,← rate]
  field_simp

theorem expect_mono (h : ∀ v, 0 ≤ v → f v ≤ g v) (k : ℕ) : expect k f ≤ expect k g := by
  apply div_le_div_of_nonneg_right _ (pow_nonneg rate_pos.le _)
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (h _ (neg_nonneg.mpr (log_nonpos (low_pos k x).le (low_le_one k x))))
    (rpow_nonneg (slope_pos k x).le _)

theorem expect_add (f g : ℝ → ℝ) (k : ℕ) :
    expect k (fun v => f v + g v) = expect k f + expect k g := by
  simp only [expect,total,mul_add,sum_add_distrib,add_div]

theorem expect_mul (c : ℝ) (f : ℝ → ℝ) (k : ℕ) :
    expect k (fun v => c * f v) = c * expect k f := by
  rw [expect,expect,total,total,← mul_div_assoc,mul_sum]
  exact congrArg (fun y : ℝ => y / rate^k) (sum_congr rfl (fun _ _ => mul_left_comm _ _ _))

theorem log_minimum (p : 0 < m) (h : m ≤ 1) :
    -log (min 1 (1/2*m)) = -log m + rise ∧
    -log (min 1 (3/2*m)) = max 0 (-log m - fall) := by
  constructor
  · rw [min_eq_right (by linarith),log_mul (by norm_num) p.ne',
      log_div one_ne_zero (by norm_num),log_one,rise]
    ring
  have e := log_mul (by norm_num : (3:ℝ)/2 ≠ 0) p.ne'
  unfold fall
  rcases le_total 1 (3/2*m) with a|a
  · rw [min_eq_left a,log_one,max_eq_left (by linarith only [e,log_nonneg a]),neg_zero]
  rw [min_eq_right a,max_eq_right (by linarith only [e,log_nonpos (by positivity) a]),e]
  ring

theorem expect_step (k : ℕ) (f : ℝ → ℝ) : expect (k+1) f = expect k (update f) := by
  rw [expect,total_prepend,expect,total,total,total,← sum_add_distrib,pow_succ,
    mul_comm (rate^k),← div_div,sum_div]
  apply congrArg (fun y : ℝ => y/rate^k)
  refine sum_congr rfl fun x _ => ?_
  have a := log_minimum (low_pos k x) (low_le_one k x)
  simp only [prepend,a.1,a.2,update,leftProb,rightProb,
    mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) (slope_pos k x).le,
    mul_rpow (by norm_num : (0:ℝ) ≤ 3/2) (slope_pos k x).le]
  ring

end
end Descent
end ConjectureLab.Collatz

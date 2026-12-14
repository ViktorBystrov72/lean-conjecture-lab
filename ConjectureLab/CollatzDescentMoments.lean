module

public import ConjectureLab.CollatzDescentLow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A two-branch summation identity

Sum a function of the terminal slope and its running minimum
over one complete binary block. Passing to the next block
keeps both extensions of every path.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

def total (k : ℕ) (f : ℝ → ℝ → ℝ) := ∑ x ∈ range (2^k), f (slope k x) (low k x)

def children (f : ℝ → ℝ → ℝ) (w m : ℝ) :=
  f (w*(1/2)) (min m (w*(1/2))) + f (w*(3/2)) (min m (w*(3/2)))

theorem total_zero (f : ℝ → ℝ → ℝ) : total 0 f = f 1 1 := by simp [total]

theorem total_step (k : ℕ) (f : ℝ → ℝ → ℝ) :
    total (k+1) f = total k (children f) := by
  rw [total,pow_succ,mul_two,sum_range_add,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have h : low k (2^k+x) = low k x := by simpa using low_lift k x 1
  rw [low_succ,low_succ,h]
  exact pair k x (fun y => f y (min (low k x) y))

theorem total_mono {f g : ℝ → ℝ → ℝ}
    (h : ∀ w m, 0 < m → m ≤ w → f w m ≤ g w m) (k : ℕ) :
    total k f ≤ total k g :=
  sum_le_sum fun x _ => h _ _ (low_pos k x) (low_le le_rfl)

def factor (s : ℝ) : ℝ := (1/2:ℝ)^s + (3/2:ℝ)^s

theorem factor_pos (s : ℝ) : 0 < factor s := by unfold factor; positivity

theorem factor_eq (s : ℝ) : factor s = (1+3^s)/2^s := by
  rw [factor,Real.div_rpow (by norm_num) (by norm_num),Real.one_rpow,
    Real.div_rpow (by norm_num) (by norm_num),add_div]

theorem free_pair (h : 0 ≤ w) (s : ℝ) :
    (w*(1/2))^s + (w*(3/2))^s = factor s * w^s := by
  rw [factor,Real.mul_rpow h (by norm_num),Real.mul_rpow h (by norm_num)]
  ring

theorem free_total (s : ℝ) (k : ℕ) : total k (fun w _ => w^s) = factor s ^ k := by
  induction k with
  | zero => simp [total_zero]
  | succ k ih =>
    rw [total_step,pow_succ',← ih,total,total,mul_sum]
    exact sum_congr rfl fun x _ => free_pair (slope_pos _ _).le s

def mass (q : ℝ) (k : ℕ) : ℝ := total k (fun _ m => m^q)

theorem mass_pos (q : ℝ) (k : ℕ) : 0 < mass q k :=
  sum_pos (fun x _ => Real.rpow_pos_of_pos (low_pos _ _) _) (nonempty_range_iff.mpr (by positivity))

theorem mass_le (p : 0 ≤ s) (h : s ≤ q) (k : ℕ) : mass q k ≤ factor s ^ k := by
  rw [← free_total,mass,total,total]
  exact sum_le_sum fun x _ =>
    (Real.rpow_le_rpow_of_exponent_ge (low_pos k x) (low_le_one _ _) h).trans
      (Real.rpow_le_rpow (low_pos _ _).le (low_le le_rfl) p)

end
end Descent
end ConjectureLab.Collatz

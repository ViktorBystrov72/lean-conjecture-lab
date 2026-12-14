module

public import ConjectureLab.CollatzDescentCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Extending the path at either end

Placing a multiplier at the beginning commutes with branching
at the end. This computes a sum with a prescribed first step
without constructing any modular inverses.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

def prepend (a : ℝ) (f : ℝ → ℝ → ℝ) (w m : ℝ) := f (a*w) (min 1 (a*m))

theorem prepend_comm (h : 0 ≤ a) (f : ℝ → ℝ → ℝ) :
    children (prepend a f) = prepend a (children f) := by
  funext w m
  unfold children prepend
  simp only [mul_min_of_nonneg _ _ h,← mul_assoc,min_assoc]

theorem total_prepend (k : ℕ) (f : ℝ → ℝ → ℝ) :
    total (k+1) f = total k (prepend (1/2) f) + total k (prepend (3/2) f) := by
  induction k generalizing f with
  | zero => rw [total_step,total_zero,total_zero,total_zero]; simp [children,prepend]
  | succ k ih =>
    rw [total_step,ih,total_step,total_step,prepend_comm (by norm_num),prepend_comm (by norm_num)]

def sums (k : ℕ) (f : ℝ → ℝ) := total k (fun _ m => f m)

theorem sums_prepend (k : ℕ) (f : ℝ → ℝ) :
    sums (k+1) f = sums k (fun m => f (m/2) + f (min 1 (3*m/2))) := by
  rw [sums,total_prepend,sums,total,total,total,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have b := low_le_one k x
  simp only [prepend, min_eq_right (by linarith only [b] : low k x/2 ≤ 1),
    show 1/2*low k x = low k x/2 by ring,show 3/2*low k x = 3*low k x/2 by ring]

theorem sums_append (f : ℝ → ℝ) (h : ∀ a b, 0 < a → a ≤ b → f a ≤ f b) (k : ℕ) :
    sums (k+1) f ≤ 2*sums k f := by
  rw [sums,total_step,sums,total,total,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have p := low_pos k x
  have l := slope_pos k x
  rw [two_mul,children]
  exact add_le_add (h _ _ (lt_min p (by positivity)) (min_le_left _ _))
    (h _ _ (lt_min p (by positivity)) (min_le_left _ _))

theorem sums_le {f g : ℝ → ℝ} (h : ∀ m, 0 < m → m ≤ 1 → f m ≤ g m) (k : ℕ) :
    sums k f ≤ sums k g :=
  sum_le_sum (s := range (2^k)) fun x _ => h _ (low_pos k x) (low_le_one k x)

end
end Descent
end ConjectureLab.Collatz

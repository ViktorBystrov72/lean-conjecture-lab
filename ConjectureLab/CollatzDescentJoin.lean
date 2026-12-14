module

public import ConjectureLab.CollatzDescentThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Concatenating slope paths

The binary summation recursion lets a path start at any
terminal slope and previous minimum. Concatenating two words
that keep their respective starting slopes keeps the original
one as well.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

def follow (a c : ℝ) (f : ℝ → ℝ → ℝ) (w m : ℝ) := f (a*w) (min c (a*m))

theorem follow_children (p : 0 ≤ a) (c : ℝ) (f : ℝ → ℝ → ℝ) :
    children (follow a c f) = follow a c (children f) := by
  funext w m
  simp only [children,follow,mul_min_of_nonneg _ _ p,← mul_assoc,min_assoc]

theorem total_join (n k : ℕ) (f : ℝ → ℝ → ℝ) :
    total (n+k) f = total n (fun w m => total k (follow w m f)) := by
  induction k generalizing f with
  | zero =>
    rw [Nat.add_zero,total,total]
    refine sum_congr rfl fun x _ => ?_
    rw [total_zero]
    simp only [follow,mul_one,min_eq_left (low_le (k := n) (x := x) le_rfl)]
  | succ k ih =>
    rw [← Nat.add_assoc,total_step,ih,total,total]
    refine sum_congr rfl fun x _ => ?_
    rw [total_step,follow_children (slope_pos n x).le]

def kept (_ m : ℝ) := mark 1 m

theorem count_eq (k : ℕ) : count k = total k kept := rfl

theorem two_kept (h : m ≤ w) (s r : ℝ) :
    kept w m * kept s r ≤ follow w m kept s r := by
  unfold follow kept mark
  by_cases e : 1 ≤ m
  · by_cases f : 1 ≤ r
    · simp [e,f,le_min e (one_le_mul_of_one_le_of_one_le (e.trans h) f)]
    simp [e,f]
    split <;> norm_num
  simp [e]

theorem count_join (n k : ℕ) : count n * count k ≤ count (n+k) := by
  rw [count_eq,count_eq,count_eq,total_join,total,total,sum_mul]
  refine sum_le_sum fun x _ => ?_
  change kept (slope n x) (low n x) * total k kept ≤
    total k (follow (slope n x) (low n x) kept)
  rw [total,total,mul_sum]
  exact sum_le_sum fun i _ => two_kept (low_le le_rfl) _ _

theorem count_one : count 1 = 1 := by
  rw [count_eq,show (1:ℕ) = 0+1 by rfl,total_step,total_zero]
  norm_num [children,kept,mark,min_def]

theorem count_ge (k : ℕ) : 1 ≤ count k := by
  induction k with
  | zero => simp [count_eq,total_zero,kept,mark]
  | succ k ih =>
    exact ih.trans (by simpa only [count_one,mul_one] using count_join k 1)

theorem count_bound (k : ℕ) : count k ≤ rate^k :=
  (count_le k critical).trans (mass_le critical_pos.le le_rfl k)

end
end Descent
end ConjectureLab.Collatz

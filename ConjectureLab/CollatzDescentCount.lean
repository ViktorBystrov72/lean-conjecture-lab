module

public import ConjectureLab.CollatzDescentPrepend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Counting paths that never fall below their starting slope

The second moment and the count of paths staying above the
barrier bound each other up to a factor five. The comparison
uses one new step, first at the front and then at the back.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

def mark (c m : ℝ) : ℝ := if c ≤ m then 1 else 0

def count (k : ℕ) := sums k (mark 1)

theorem mark_mono (c : ℝ) (h : m ≤ w) : mark c m ≤ mark c w := by
  unfold mark
  split <;> split <;> linarith

theorem count_le (k : ℕ) (q : ℝ) : count k ≤ mass q k := by
  refine sums_le (f := mark 1) (g := fun m => m^q) ?_ k
  intro m p h
  rw [mark]
  split
  · rename_i a
    rw [le_antisymm h a,Real.one_rpow]
  positivity

theorem count_nonneg (k : ℕ) : 0 ≤ count k := by
  unfold count sums total
  exact sum_nonneg fun _ _ => by simp only [mark]; split <;> norm_num

theorem count_step (k : ℕ) : count (k+1) ≤ 2*count k :=
  sums_append _ (fun _ _ _ h => mark_mono _ h) _

theorem mass_step (p : 0 ≤ q) (k : ℕ) : mass q (k+1) ≤ 2*mass q k :=
  sums_append (fun m => m^q) (fun _ _ a b => Real.rpow_le_rpow a.le b p) _

theorem mark_pay (h : 0 < m) (b : m ≤ 1) :
    10*m^2 ≤ 4*((m/2)^2 + (min 1 (3*m/2))^2) +
      5*(mark 1 (m/2) + mark 1 (min 1 (3*m/2))) := by
  rw [mark,ite_eq_right (by linarith : ¬1 ≤ m/2)]
  rcases lt_or_ge (3*m/2) 1 with l|l
  · rw [min_eq_right l.le,mark,ite_eq_right l.not_ge]
    linarith only
  rw [min_eq_left l,mark,ite_eq_left le_rfl]
  linarith only [pow_le_pow_left₀ h.le b 2]

theorem combined (k : ℕ) : 10*mass 2 k ≤ 4*mass 2 (k+1) + 5*count (k+1) := by
  have e (n : ℕ) : mass 2 n = sums n (fun m => m^2) := by simp [mass,sums]
  rw [e,e,count,sums_prepend,sums_prepend]
  unfold sums total
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun x _ => mark_pay (low_pos _ _) (low_le_one _ _)

theorem count_compare (k : ℕ) : mass 2 k ≤ 5*count k := by
  linarith only [combined k,mass_step (by norm_num : (0:ℝ)≤2) k,count_step k]

end
end Descent
end ConjectureLab.Collatz

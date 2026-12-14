module

public import ConjectureLab.CollatzDescentValley
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Dyadic grouping without loss at the endpoint

Group the terms with indices from 2^k through 2^(k+1)-1.
All terms are nonnegative, and the term at zero is carried
separately. A comparison across two such groupings will also
be useful for weighted counts.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

variable {f g : ℕ → ℝ}

def block (f : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range (2^k), f (2^k+i)

theorem block_nonneg (h : ∀ x, 0 ≤ f x) (k : ℕ) : 0 ≤ block f k :=
  sum_nonneg fun _ _ => h _

theorem regroup (f : ℕ → ℝ) (n : ℕ) :
    ∑ x ∈ range (2^n), f x = f 0 + ∑ k ∈ range n, block f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_two,sum_range_add,ih,sum_range_succ,← add_assoc]
    rfl

theorem dyadic_iff (h : ∀ x, 0 ≤ f x) : Summable f ↔ Summable (block f) := by
  constructor
  · intro a
    refine summable_of_sum_range_le (block_nonneg h) (c := ∑' x, f x) fun n => ?_
    have b := a.sum_le_tsum (range (2^n)) (fun x _ => h x)
    rw [regroup] at b
    exact (le_add_of_nonneg_left (h 0)).trans b
  intro a
  refine summable_of_sum_range_le h (c := f 0 + ∑' k, block f k) fun n => ?_
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.lt_two_pow_self (n := n)).le)
    (fun i _ _ => h i)).trans ?_
  rw [regroup]
  exact add_le_add le_rfl (a.sum_le_tsum _ (fun _ _ => block_nonneg h _))

theorem dyadic_bound (h : ∀ x, 0 ≤ f x) (b : ∀ k, block f k ≤ g k) (d : Summable g) :
    ∑' x, f x ≤ f 0 + ∑' k, g k := by
  have a := Summable.of_nonneg_of_le (block_nonneg h) b d
  apply ((dyadic_iff h).mpr a).tsum_le_of_sum_range_le
  intro n
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.lt_two_pow_self (n := n)).le)
    (fun i _ _ => h i)).trans ?_
  rw [regroup]
  exact add_le_add le_rfl ((sum_le_sum (fun i _ => b i)).trans
    (d.sum_le_tsum _ (fun i _ => (block_nonneg h _).trans (b i))))

theorem side_log (b : x < 2^k) : Nat.log 2 (2^k+x) = k :=
  Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_add_right _ _) (by rw [pow_succ]; omega)

end
end Descent
end ConjectureLab.Collatz

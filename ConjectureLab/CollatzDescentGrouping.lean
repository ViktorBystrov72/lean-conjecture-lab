module

public import ConjectureLab.CollatzDescentWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# From a binary sum to a series over positive integers

A dyadic sum may be replaced by any uniformly comparable
nonnegative sequence. For nonnegative weights the comparison
in the upper direction needs no constant within each block.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

variable {f g : ℕ → ℝ}

theorem weight_iff (a : ℝ) (h : ∀ x, 0 ≤ f x) :
    Summable (weight a f) ↔ Summable (fun k => block f k / (2^a)^k) := by
  rw [dyadic_iff (weight_pos a h)]
  constructor
  · intro d
    exact Summable.of_nonneg_of_le (fun k => div_nonneg (block_nonneg h k) (by positivity))
      (fun k => (block_comp a h k).2) (d.mul_left (2^|a|))
  exact fun d => Summable.of_nonneg_of_le (block_nonneg (weight_pos a h))
    (fun k => (block_comp a h k).1) (d.mul_left (2^|a|))

theorem compare_iff (a : ℝ) (h : ∀ x, 0 ≤ f x) (p : ∀ k, 0 ≤ g k)
    (b : ∀ k, block f k ≤ c*g k) (l : ∀ k, g k ≤ c*block f k) :
    Summable (weight a f) ↔ Summable (fun k => g k / (2^a)^k) := by
  rw [weight_iff a h]
  constructor
  · intro d
    refine Summable.of_nonneg_of_le (fun k => div_nonneg (p k) (by positivity)) ?_ (d.mul_left c)
    intro k
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (l k) (by positivity)
  intro d
  refine Summable.of_nonneg_of_le (fun k => div_nonneg (block_nonneg h k) (by positivity))
    ?_ (d.mul_left c)
  intro k
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (b k) (by positivity)

theorem weight_upper (p : 0 ≤ a) (b : ∀ x, 0 ≤ f x) (k : ℕ) :
    block (weight a f) k ≤ block f k / (2^a)^k := by
  rw [block,block,sum_div]
  refine sum_le_sum fun i _ => ?_
  have h : (2:ℝ)^k ≤ ((2^k+i:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right (2^k) i
  refine (show weight a f (2^k+i) ≤ ((2:ℝ)^k)^(-a)*f (2^k+i) from ?_).trans_eq ?_
  · rw [weight,ite_eq_right (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) h
      (neg_nonpos.mpr p)) (b _)
  rw [power_block,one_div,inv_mul_eq_div]

end
end Descent
end ConjectureLab.Collatz

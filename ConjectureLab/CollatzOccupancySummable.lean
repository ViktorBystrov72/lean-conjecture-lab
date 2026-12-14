module

public import ConjectureLab.CollatzOccupancyWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Summing the contribution from words above both barriers

A discrete summation by parts costs a convergent p-series.
The growth of the time weight is strictly slower than the
decay of the remaining credit.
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

def term (k : ℕ) := poly power k * moment above below k
def balance (k : ℕ) := poly power k * credit k

theorem term_nonneg (k : ℕ) : 0 ≤ term k :=
  mul_nonneg (poly_pos _ _).le (moment_nonneg _ _ _)

theorem balance_nonneg (k : ℕ) : 0 ≤ balance k :=
  mul_nonneg (poly_pos _ _).le (credit_nonneg _)

theorem polynomial_step (k : ℕ) :
    discount * gain * term k ≤ balance k - balance (k+1) + remainder k := by
  have a := mul_le_mul_of_nonneg_right (poly_increment k) (credit_nonneg (k+1))
  have b := mul_le_mul_of_nonneg_left (credit_step k) (poly_pos power k).le
  rw [term,balance,balance]
  linarith only [a,b,correction_bound k]

theorem term_bound (n : ℕ) :
    ∑ i ∈ range n, term i ≤ (balance 0 + ∑' i, remainder i) / (discount * gain) := by
  rw [le_div_iff₀ (mul_pos discount_pos gain_pos),mul_comm,mul_sum]
  refine (sum_le_sum (fun i _ => polynomial_step i)).trans ?_
  rw [sum_add_distrib,sum_range_sub']
  exact add_le_add (sub_le_self _ (balance_nonneg n))
    (summable_remainder.sum_le_tsum _ (fun i _ => remainder_nonneg i))

theorem term_summable : Summable term :=
  summable_of_sum_range_le term_nonneg term_bound

end
end Occupancy
end ConjectureLab.Collatz

module

public import ConjectureLab.CollatzSlopeCharges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A uniform positive lower bound for the second moment

Only a bounded fraction of the weighted starts have large offset.
The other starts give the required number of different targets
even after allowing four hundred starts for each target.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace SlopeLaw
open Finset

noncomputable section

open InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

theorem large_offsets (d t : ℕ) :
    20*(t.choose d : ℝ) ≤ 20*((short 400 d t).card : ℝ) + roots d t := by
  classical
  have h (x : ℕ) (_ : x ∈ starts d t) :
      (20:ℝ) ≤ (if error t x < (400:ℕ) then 20 else 0) + Real.sqrt (error t x) := by
    split
    · exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    · rw [zero_add,Real.le_sqrt (by norm_num) (error_nonneg _ _)]
      norm_num at *
      assumption
  have b := sum_le_sum h
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    starts_count,mul_comm _ (20:ℝ),mul_comm _ (20:ℝ)] at b
  exact b

theorem distinct_bound (pos : 0 < d) (t : ℕ) :
    20*(t.choose d : ℝ) ≤ 8000*((hits d t).card : ℝ) + roots d t := by
  have b : ((short 400 d t).card : ℝ) ≤ (hits d t).card*400 := by
    exact_mod_cast short_bound pos 400 t
  linarith only [large_offsets d t,b]

theorem weighted_bound (pos : 0 < d) (n : ℕ) :
    20 * (∑ t ∈ range n, ticket d t * (t.choose d : ℝ)) ≤
      8000 * (∑ t ∈ range n, ticket d t * ((hits d t).card : ℝ)) + 13 := by
  refine le_trans ?_ (add_le_add le_rfl (budget_le d n))
  rw [budget,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (distinct_bound pos t) (ticket_pos d t).le]

theorem square_ge (pos : 0 < d) : 7/8000 ≤ square d := by
  have h := le_of_tendsto_of_tendsto
    ((tickets d).tendsto_sum_nat.const_mul 20)
    (((hit_tickets d).tendsto_sum_nat.const_mul 8000).add_const 13)
    (Eventually.of_forall (weighted_bound pos))
  linarith only [h]

end
end SlopeLaw
end ConjectureLab.Collatz

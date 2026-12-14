module

public import ConjectureLab.CollatzOccupancyAmount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The small target weights below the source cutoff

At most the capacity of the initial interval can be
active. Multiplying that count by the threshold pays for
all the additional terms dropped from the partial row.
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

theorem clock_le (a : long (5*k) d) : k ≤ d := by unfold long at a; nlinarith

theorem clock_small (a : long (5*k) d) : long k d :=
  (Nat.mul_le_mul (show k ≤ 5*k by omega) (show k+3 ≤ 5*k+3 by omega)).trans a

theorem discarded (a : long (5*k) d) :
    scale k * (partialRow d k - amount d k) ≤ density k := by
  classical
  let S := (range (2^k)).filter (OddMass.Active d)
  have b : Inside 0 k S := fun _ h =>
    ⟨Nat.zero_le _,by rw [zero_add]; exact mem_range.mp (mem_filter.mp h).1⟩
  have g := leaders_bound b (clock_small a) (fun _ h => by
    obtain ⟨_,t⟩ := (mem_filter.mp h).2
    exact ⟨d,le_rfl,t.leader⟩)
  have e : partialRow d k - amount d k ≤ ∑ _x ∈ S, 1/(2:ℝ)^k := by
    unfold S
    rw [partialRow,threshold_term (clock_le a),← sum_sub_distrib,sum_filter]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : OddMass.Active d x
    · rw [ite_eq_left hx]
      split
      · rw [sub_self]; positivity
      rw [sub_zero]
      exact le_of_not_gt (by assumption)
    rw [ite_eq_right hx,OddMass.term,ite_eq_right hx,
      ite_eq_right (by push Not; positivity : ¬ 1/(2:ℝ)^k < 0),sub_zero]
  refine (mul_le_mul_of_nonneg_left e (scale_pos k).le).trans (le_trans ?_ g)
  rw [sum_const,nsmul_eq_mul,scale_eq]
  exact le_of_eq (by field_simp)

def truncation (k : ℕ) := allowance k + density k

theorem truncation_sum : Summable truncation := allowance_sum.add density_summable

theorem scan_error (a : long (5*k) d) :
    scale k * (OddMass.row d - amount d k) ≤ truncation k := by
  rw [truncation]
  linarith only [row_bound a,discarded a]

theorem scan_lower (a : long (5*k) d) : amount d k ≤ OddMass.row d :=
  (amount_le (clock_le a)).trans (partialRow_le _ _)

end
end Occupancy
end ConjectureLab.Collatz

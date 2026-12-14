module

public import ConjectureLab.CollatzOccupancyTransport
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The summable kernel for losses of binary width

Removing j bits costs at most a factor j+1 in the extra
polynomial weight. The geometric gain dominates that cost
and the number of eligible times.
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

def ratio := (3/2:ℝ)/rate
def kernel (j : ℕ) := 3*((j:ℝ)+1)*ratio^j

theorem ratio_pos : 0 < ratio := div_pos (by norm_num) rate_pos
theorem ratio_lt : ratio < 1 := (div_lt_one rate_pos).mpr rate_lower

theorem kernel_nonneg (j : ℕ) : 0 ≤ kernel j :=
  mul_nonneg (by positivity) (pow_nonneg ratio_pos.le _)

theorem kernel_summable : Summable kernel := by
  have h : ‖ratio‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos ratio_pos]; exact ratio_lt
  have a := summable_pow_mul_geometric_of_norm_lt_one 1 h
  have b := summable_geometric_of_lt_one ratio_pos.le ratio_lt
  refine ((a.add b).mul_left 3).congr fun i => ?_
  simp only [pow_one,kernel]
  ring

theorem kernel_small :
    ∃ n : ℕ, 3 ≤ n ∧ ∀ k, ∑ j ∈ losses n k, kernel j ≤ 1/2 := by
  have e := kernel_summable.hasSum.tendsto_sum_nat
  obtain ⟨n,h,l⟩ := ((e.eventually (lt_mem_nhds
    (by linarith : (∑' j, kernel j) - 1/2 < ∑' j, kernel j))).and
    (eventually_ge_atTop 3)).exists
  refine ⟨n,l,fun k => ?_⟩
  have b : Disjoint (range n) (losses n k) := by
    refine disjoint_left.mpr fun j a r => ?_
    exact (mem_range.mp a).not_ge (mem_filter.mp r).2
  have u := kernel_summable.sum_le_tsum (range n ∪ losses n k) (fun j _ => kernel_nonneg j)
  rw [sum_union b] at u
  linarith only [u,h]

theorem weight_shift (h : j ≤ k) : weight k ≤ (j+1:ℝ) * weight (k-j) := by
  have e : (k:ℝ)+1 ≤ (j+1:ℝ)*((↑(k-j):ℝ)+1) := by
    rw [Nat.cast_sub h]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) j)
      (sub_nonneg.mpr ((Nat.cast_le (α := ℝ)).mpr h))]
  rw [weight,weight,poly,poly]
  refine (rpow_le_rpow (by positivity) e (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
  rw [mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le
    (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by norm_num)) (by positivity)

end
end Occupancy
end ConjectureLab.Collatz

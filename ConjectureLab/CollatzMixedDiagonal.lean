module

public import ConjectureLab.CollatzMixedPrefix
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Summing the limits at fixed differences

Reverse the order in the cross term so each index has a fixed
separation. The geometric majorant is uniform even when the
number of terms grows.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace MixedSlopes
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def line (n d : ℕ) := if d < n then pair (n-d) (d+1) else 0

theorem line_limit (d : ℕ) :
    Tendsto (fun n => line n d) atTop (nhds (corr (d+1))) := by
  apply (tendsto_add_atTop_iff_nat d).mp
  exact (corr_converges (d+1)).congr' (eventually_atTop.2 ⟨1,fun i hi => by
    simp only [line,ite_eq_left (show d < i+d by omega),Nat.add_sub_cancel]⟩)

theorem line_le (n d : ℕ) : ‖line n d‖ ≤ 23*decay^(d+1) := by
  rw [line,Real.norm_eq_abs]
  split
  · rename_i h
    rw [abs_of_nonneg (pair_nonneg _ _)]
    exact pair_bound (by omega) _
  · rw [abs_zero]
    exact mul_nonneg (by norm_num) (pow_nonneg decay_pos.le _)

theorem cross_eq (n : ℕ) : cross n = ∑' d, line n d := by
  rw [tsum_eq_sum (s := range n) (fun d h => by simp [line,mt mem_range.mpr h]),
    cross,← sum_range_reflect (fun i => pair (i+1) (n-i)) n]
  apply sum_congr rfl
  intro d a
  have h := mem_range.mp a
  rw [line,ite_eq_left h,show n-1-d+1=n-d by omega,show n-(n-1-d)=d+1 by omega]

theorem cross_limit : Tendsto cross atTop (nhds (∑' d, corr (d+1))) := by
  rw [show cross = fun n => ∑' d, line n d from funext cross_eq]
  refine tendsto_tsum_of_dominated_convergence (bound := fun d => 23*decay^(d+1))
    ?_ line_limit (Eventually.of_forall line_le)
  exact ((summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one decay_pos.le decay_lt)).mul_left _

def coefficient : ℝ := SlopeLaw.limit + 2 * ∑' d, corr (d+1)

theorem coefficient_gt : SlopeLaw.limit < coefficient := by
  have h := (summable_nat_add_iff 1).mpr corr_summable
  have a := h.le_tsum 0 (fun i _ => (corr_pos _).le)
  unfold coefficient
  linarith only [a,corr_pos 1]

theorem increments :
    Tendsto (fun n => second (n+1) - second n) atTop (nhds coefficient) := by
  simp_rw [second_step]
  have h := ((tendsto_add_atTop_iff_nat 1).mpr mean_zero).const_mul 2
  rw [mul_zero] at h
  have a := ((tendsto_add_atTop_iff_nat 1).mpr converges_square).add h
  rw [add_zero] at a
  exact a.add (cross_limit.const_mul 2)

end
end MixedSlopes
end ConjectureLab.Collatz

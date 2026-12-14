module

public import ConjectureLab.CollatzCycleRowReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A common row bounds a family of cycles

At a common depth in all the bands, disjoint cycles contribute
disjoint sets of targets. Repeated period lengths count with
multiplicity. The first estimate keeps each individual gap.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CycleRows
open Finset

noncomputable section

open OddMass InverseMass Partners Periods Filter

variable {x y z n m i j t d k r b u p : ℕ}


variable {ι : Type*} {s : Finset ι} {N P : ι → ℕ}

theorem subtotal_sum (pd : 0 < d)
    (a : ∀ i ∈ s, Periods.Lap (N i) (P i))
    (sep : (↑s : Set ι).PairwiseDisjoint (fun i => vertices (N i) (P i))) :
    ∑ i ∈ s, subtotal (N i) (P i) d ≤ row d := by
  have sub (i : ι) : smallOdds (N i) (P i) d ⊆ vertices (N i) (P i) :=
    (filter_subset _ _).trans (filter_subset _ _)
  have dis : (↑s : Set ι).PairwiseDisjoint (fun i => smallOdds (N i) (P i) d) :=
    fun i hi j hj ne => (sep hi hj ne).mono (sub i) (sub j)
  unfold subtotal
  rw [← sum_biUnion dis]
  apply sum_in_row pd
  intro x hx
  obtain ⟨i,hi,m⟩ := mem_biUnion.mp hx
  exact small_properties (a i hi) m

theorem joint_weighted (pd : 0 < d)
    (a : ∀ i ∈ s, Periods.Lap (N i) (P i))
    (sep : (↑s : Set ι).PairwiseDisjoint (fun i => vertices (N i) (P i)))
    (b : ∀ i ∈ s, band (P i) (oddSteps (P i) (N i)) d) :
    ∑ i ∈ s, (P i:ℝ)*Real.exp (-gap (P i) (oddSteps (P i) (N i))) ≤
      4*Real.exp 1*d*row d := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (subtotal_sum pd a sep)
    (by positivity : (0:ℝ) ≤ 4*Real.exp 1*d))
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  apply (subtotal_in_band (a i hi) (b i hi) le_rfl).trans_eq
  rw [Real.exp_add]
  ring

theorem joint_periods (pd : 0 < d)
    (a : ∀ i ∈ s, Periods.Lap (N i) (P i))
    (sep : (↑s : Set ι).PairwiseDisjoint (fun i => vertices (N i) (P i)))
    (b : ∀ i ∈ s, band (P i) (oddSteps (P i) (N i)) d)
    {G : ℝ} (g : ∀ i ∈ s, gap (P i) (oddSteps (P i) (N i)) ≤ G) :
    ∑ i ∈ s, (P i:ℝ) ≤ 4*Real.exp (1+G)*d*row d := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (subtotal_sum pd a sep)
    (by positivity : (0:ℝ) ≤ 4*Real.exp (1+G)*d))
  rw [mul_sum]
  exact sum_le_sum fun i hi => subtotal_in_band (a i hi) (b i hi) (g i hi)

end
end CycleRows
end ConjectureLab.Collatz

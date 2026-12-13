module

public import ConjectureLab.CollatzMixedDiagonal
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Linear growth of the second moment of partial sums

The average squared partial sum divided by the number of positive
depths has a positive limit. The linear coefficient is the sum
of the limiting products in the two directions.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace MixedSlopes
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

theorem linear_growth :
    Tendsto (fun n => second n / n) atTop (nhds coefficient) := by
  have h := increments.cesaro
  simp_rw [sum_range_sub second] at h
  have z := (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (second 0)
  rw [zero_mul] at z
  have a := h.add z
  rw [add_zero] at a
  apply a.congr'
  exact Eventually.of_forall fun n => by simp only [Function.comp_apply]; ring

theorem coefficient_pos : 0 < coefficient := SlopeLaw.limit_pos.trans coefficient_gt

theorem second_large :
    ∀ᶠ n in atTop, (7/8000:ℝ) * n < second n := by
  have h := linear_growth.eventually (lt_mem_nhds (limit_ge.trans_lt coefficient_gt))
  apply (h.and (eventually_ge_atTop 1)).mono
  intro n a
  exact (lt_div_iff₀ (by exact_mod_cast a.2 : 0 < (n:ℝ))).mp a.1

theorem second_unbounded : Tendsto second atTop atTop :=
  tendsto_atTop_mono' _ (second_large.mono fun _ h => h.le)
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num))

theorem positive_depth_law :
    Tendsto (fun n =>
      (∑ y ∈ units n, (∑ i ∈ range (n+1), best y i)^2) / (3^n*n)) atTop
      (nhds coefficient) := by
  apply linear_growth.congr'
  exact eventually_atTop.2 ⟨1,fun n pn => by
    dsimp only
    rw [second_full pn,expect,div_div]
    simp_rw [section_eq]⟩

end
end MixedSlopes
end ConjectureLab.Collatz

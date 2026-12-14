module

public import ConjectureLab.CollatzDescentObstacles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A limitation of the test below 2^20

The contributions at lengths 32, 33 and 34 already prevent
a strict certificate at level 19 when all three lengths are
left untested. This statement is uniform in N and time.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem path_table : pathCount 32 = 41347483 ∧ pathCount 33 = 82694966 ∧
    pathCount 34 = 151917636 := by decide +kernel

theorem three_blocks :
    1/(4:ℝ)^19 < ∑ j ∈ ({32,33,34} : Finset ℕ), untested j := by
  simp only [untested,← pathCount_eq]
  norm_num [path_table.1,path_table.2.1,path_table.2.2]

theorem requires_33 (a : score k n t < 1/(4:ℝ)^19) : 33 ≤ k := by
  by_contra! h
  apply a.not_ge
  rcases le_or_gt k n with l|l
  · refine three_blocks.le.trans (untested_subset l t ?_)
    intro j b
    simp at b
    omega
  have g : envelope 32 ≤ envelope n := by
    unfold envelope
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
  exact ((by norm_num [envelope] : 1/(4:ℝ)^19 ≤ envelope 32).trans g).trans
    (le_add_of_nonneg_left (sum_nonneg fun i _ => band_nonneg _ _ _))

theorem waiting_703 : Stays 80 703 := by
  rw [stays_valley]
  decide +kernel

theorem requires_81 (a : score k n t < 1/(4:ℝ)^9) : 81 ≤ t := by
  obtain ⟨i,b,g⟩ := score_stops a (by decide : 1 < 703) (by decide)
  by_contra! h
  exact g.not_ge (waiting_703 i (by omega))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem waiting_1027431 : Stays 182 1027431 := by
  rw [stays_valley]
  decide +kernel

theorem requires_183 (a : score k n t < 1/(4:ℝ)^19) : 183 ≤ t := by
  obtain ⟨i,b,g⟩ := score_stops a (by decide : 1 < 1027431) (by decide)
  by_contra! h
  exact g.not_ge (waiting_1027431 i (by omega))

end
end Descent
end ConjectureLab.Collatz

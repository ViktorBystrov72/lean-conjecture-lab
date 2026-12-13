module

public import ConjectureLab.CollatzSlopeLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Strict decrease to a positive limit

The overlap losses at consecutive depths telescope. Their sum
is finite, and the limit left after subtracting all losses is
strictly positive.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace SlopeLaw
open Finset

noncomputable section

open InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def limit : ℝ := ⨅ i : ℕ, square (i+1)

theorem decreasing : StrictAnti fun d => square (d+1) :=
  strictAnti_nat_of_succ_lt fun d => square_lt (Nat.succ_pos d)

theorem limit_ge : 7/8000 ≤ limit :=
  le_ciInf fun d => square_ge (Nat.succ_pos d)

theorem limit_pos : 0 < limit := lt_of_lt_of_le (by norm_num) limit_ge

theorem bounded : BddBelow (Set.range fun d => square (d+1)) := by
  refine ⟨7/8000,?_⟩
  rintro _ ⟨d,rfl⟩
  exact square_ge (Nat.succ_pos d)

theorem limit_lt (pos : 0 < d) : limit < square d :=
  (ciInf_le bounded d).trans_lt (square_lt pos)

theorem converges_square : Tendsto square atTop (nhds limit) :=
  (tendsto_add_atTop_iff_nat 1).mp (tendsto_atTop_ciInf decreasing.antitone bounded)

theorem first_cost : cost 1 1 = 2 ∧ cost 1 2 = 1 := by
  have h := cost_le (show Path 2 1 1 1 by unfold Partners.Path; decide +kernel)
  have k := cost_le (show Path 1 1 1 2 by unfold Partners.Path; decide +kernel)
  obtain ⟨x,p⟩ := cost_spec 1 (by decide : ¬3 ∣ 1)
  obtain ⟨z,q⟩ := cost_spec 1 (by decide : ¬3 ∣ 2)
  have a := oddSteps_le (cost 1 1) x
  have b := oddSteps_le (cost 1 2) z
  rw [p.2] at a
  rw [q.2] at b
  refine ⟨?_,by omega⟩
  by_contra ne
  rw [show cost 1 1 = 1 by omega] at p
  simp only [Partners.Path,oddSteps,orbit,shortcut] at p
  split_ifs at p <;> omega

theorem first_square : square 1 = 15/16 := by
  rw [square_eq,prices,show units 1 = {1,2} by unfold units; decide +kernel]
  norm_num [first_cost.1,first_cost.2]

theorem losses : HasSum (fun i : ℕ => (3:ℝ)^(i+1)*penalty (1/4) (i+1)) (15/16-limit) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => mul_nonneg (by positivity)
    (penalty_pos (by norm_num) (Nat.succ_pos i)).le)]
  simp_rw [← square_diff (Nat.succ_pos _)]
  have h (n : ℕ) : (∑ i ∈ range n, (square (i+1)-square (i+1+1))) =
      15/16 - square (n+1) := by
    rw [← first_square]
    exact sum_range_sub' (fun i => square (i+1)) n
  simp_rw [h]
  exact ((tendsto_add_atTop_iff_nat 1).mpr converges_square).const_sub _

end
end SlopeLaw
end ConjectureLab.Collatz

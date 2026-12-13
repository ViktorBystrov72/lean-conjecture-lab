module

public import ConjectureLab.CollatzHarmonicWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The limit of each start weight

The adjusted reciprocal already tends to the largest balance
function. On escape the difference between the two reciprocals
vanishes. On repetition a factor of two suffices.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace OddMass
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

theorem height_identity (px : 0 < x) (t : ℕ) :
    (height t x)⁻¹ = (adjusted t x)⁻¹ * (1+1/(orbit shortcut t x:ℝ)) := by
  have := shortcut_positive px t
  rw [height,adjusted]
  field_simp

theorem height_limit (px : 0 < x) :
    Tendsto (fun t => (height t x)⁻¹) atTop (nhds (survival x)) := by
  by_cases h : InjectiveOrbit x
  · have p : Tendsto (fun t => orbit shortcut t x) atTop atTop :=
      tendsto_atTop.2 fun n => eventually_atTop.2 ((injectiveOrbit_iff_escape x).mp h n)
    have q := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp p).const_div_atTop (1:ℝ)
    have r := (survival_limit x).mul (q.const_add 1)
    rw [add_zero,mul_one] at r
    exact r.congr' (Eventually.of_forall fun t => (height_identity px t).symm)
  have z := survival_balance.zero_of_repeat (by decide) px h
  have c := (survival_limit x).mul_const 2
  rw [z,zero_mul] at c
  rw [z]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds c ?_ ?_
  · intro t
    dsimp only
    unfold height
    positivity
  · intro t
    dsimp only
    have r : (1:ℝ) ≤ orbit shortcut t x := by exact_mod_cast shortcut_positive px t
    rw [height_identity px]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (adjusted_pos t x)).le
    linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) r]

theorem weight_limit (px : 0 < x) :
    Tendsto (fun d => weight d x) atTop (nhds (survival x)) := by
  obtain ⟨T,Y,r⟩ := readings px
  refine ((height_limit px).comp (r.times px)).congr' (Eventually.of_forall fun d => ?_)
  dsimp only [Function.comp_apply]
  rw [← level_height,(r.path px d).2,weight]

end
end OddMass
end ConjectureLab.Collatz

module

public import ConjectureLab.CollatzIncrementTiming
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint checks for the plateau of the source 27
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

set_option maxHeartbeats 4000000 in
theorem small : Cleared 5 27 := by
  rw [cleared_iff]
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem last27 : retains 39 27 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem last41 : retains 38 41 = true := by decide +kernel

theorem lost27 : Drop 40 27 := by
  apply (drop_iff (by decide : 0 < 27)).mpr
  refine ⟨37,3569835538891,by decide,?_⟩
  have e := image_of_path (show Path 66 40 27 5 by unfold Partners.Path; decide +kernel)
  rw [e,← mul_assoc,← pow_add]
  exact image_of_path (show Path 103 40 3569835538891 5 by unfold Partners.Path; decide +kernel)

theorem lost41 : Drop 39 41 := by
  apply (drop_iff (by decide : 0 < 41)).mpr
  refine ⟨37,5354753308337,by decide,?_⟩
  have e := image_of_path (show Path 65 39 41 5 by unfold Partners.Path; decide +kernel)
  rw [e,← mul_assoc,← pow_add]
  exact image_of_path (show Path 102 39 5354753308337 5 by unfold Partners.Path; decide +kernel)

theorem first_drops (d : ℕ) : (Drop d 27 ↔ 40 ≤ d) ∧ (Drop d 41 ↔ 39 ≤ d) := by
  have a := (retains_iff (by decide : ¬2 ∣ 27)).mp last27
  have b := (retains_iff (by decide : ¬2 ∣ 41)).mp last41
  exact ⟨⟨fun e => le_of_not_gt fun l => a (e.later (by decide) (by omega)),
      lost27.later (by decide)⟩,
    ⟨fun e => le_of_not_gt fun l => b (e.later (by decide) (by omega)),
      lost41.later (by decide)⟩⟩

theorem early : 1/9 ≤ maximum 4 := by
  have e : rate 4 9 = 1/9 := by
    have g := (full_iff (x:=9) (d:=4) (by decide)).mpr
    norm_num only [Nat.cast_ofNat] at g
    refine g ?_
    refine ⟨⟨by decide,by decide,(retains_iff (by decide : ¬2 ∣ 9)).mp ?_⟩,?_⟩
    · decide +kernel
    rw [grow_odd (by decide : 9%2=1),show 3*9+1=2^2*7 by rfl,
      drop_scale (by decide : 0 < 7)]
    exact (retains_iff (by decide : ¬2 ∣ 7)).mp (by decide +kernel)
  exact e.symm.trans_le (rate_bound 4 9)

end
end ConjectureLab.Collatz.Increments

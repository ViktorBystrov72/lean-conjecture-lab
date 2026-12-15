module

public import ConjectureLab.CollatzIncrementBoolean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact values and boundary cases of the diagonal test
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

theorem five : diagonal 5 = 373/2560 := by
  have p : passes 5 373 2560 = true := by decide +kernel
  have h := (passes_iff (by decide : 373 ≤ 2560) (by decide)).mp p
  norm_num only [Nat.cast_ofNat] at h
  refine le_antisymm h ?_
  have q := largest (by decide : 0 < 5) (show Path 9 5 9 5 by
    unfold Partners.Path; decide +kernel)
  rw [diag_eq (by decide : ¬3 ∣ 5)]
  norm_num [score] at q ⊢
  linarith only [q]

theorem eight : passes 8 3 7 = true := by decide +kernel

theorem small_windows : windowCheck 2 2 = true ∧ windowCheck 3 3 = false := by
  decide +kernel

end
end ConjectureLab.Collatz.Increments

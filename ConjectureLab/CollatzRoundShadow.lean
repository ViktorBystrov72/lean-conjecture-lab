module

public import ConjectureLab.CollatzJointHigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A final binary interval for the short auxiliary return test
-/

@[expose] public section
namespace ConjectureLab.Collatz.Rounding

open Filter Finset ResidueBounds Joint

noncomputable section

set_option maxRecDepth 8192 in
set_option maxHeartbeats 690000000 in
theorem extra_interval : inspect 19 237 3145730 3 7 2 = true := by
  iterate 9 all_goals first | apply inspect_done; decide +kernel | apply inspect_join
  all_goals decide +kernel

theorem vanishing {x k : ℕ} (l : x < edge 19) (p : 256 ≤ k) : fee k x = 0 := by
  by_cases u : x < 2097152
  · exact fee_vanish u (by omega)
  change x < 3145728 at l
  rcases Nat.even_or_odd x with ⟨q,e⟩ | ⟨q,e⟩
  · rw [show x = 2*q by omega,even_fee]
  have a := inspect_sound (q := q-1048576) extra_interval (by decide)
    (by rw [show (2:ℕ)^19 = 524288 by decide]; omega)
  rw [show 3145730+3*(q-1048576) = 3*q+2 by omega] at a
  apply le_antisymm _ (fee_nonneg _ _)
  apply (fee_anti x p).trans
  change fee 256 x ≤ 0
  rw [show x=2*q+1 by omega,odd_fee,charge]
  norm_num at a
  exact max_le le_rfl (by linarith only [a])

end
end ConjectureLab.Collatz.Rounding

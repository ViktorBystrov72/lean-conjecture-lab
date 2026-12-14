module

public import ConjectureLab.CollatzResidueShadow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A finite certificate for vanishing charges below the high range
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ResidueBounds

noncomputable section

open Finset Filter Partners Savings InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem inspect_done (p : a ≤ 2*b) : inspect (k+1) t x m a b = true := by
  rw [inspect,ite_eq_left p]

theorem inspect_join
    (l : inspect k t (shortcut x) (if x%2=0 then m else 3*m) (raiseNum x a b) (2*b) = true)
    (r : inspect k t (shortcut (x+m)) (if (x+m)%2=0 then m else 3*m)
      (raiseNum (x+m) a b) (2*b) = true) : inspect (k+1) t x m a b = true := by
  rw [inspect,l,r]
  simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 700000000 in
theorem shadow_table : inspect 20 235 2 3 7 2 = true := by
  iterate 9 all_goals first | apply inspect_done; decide +kernel | apply inspect_join
  all_goals decide +kernel

theorem fee_vanish (h : x < 2097152) (l : 255 ≤ k) : fee k x = 0 := by
  have u : fee 255 x = 0 := no_fee shadow_table h
  exact le_antisymm ((fee_anti x l).trans_eq u) (fee_nonneg _ _)

end
end ResidueBounds
end ConjectureLab.Collatz

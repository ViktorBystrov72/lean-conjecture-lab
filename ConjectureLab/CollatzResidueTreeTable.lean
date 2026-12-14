module

public import ConjectureLab.CollatzResidueTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Mean potential after seventeen inverse steps
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ResidueBounds

noncomputable section

open Finset Filter Partners Savings InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 50000000 in
theorem upper_table : upper 17 2 1 ≤ 85300 * 2^17 := by decide +kernel

theorem mean_bound : mean 17 potential ≤ 853/1000 := by
  have h := mean_upper upper_table
  norm_num at h ⊢
  exact h

end
end ResidueBounds
end ConjectureLab.Collatz

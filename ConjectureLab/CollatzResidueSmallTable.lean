module

public import ConjectureLab.CollatzResidueSmall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# First visits below the cutoff with a bound on the correction
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ResidueBounds

noncomputable section

open Finset Filter Partners Savings InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000000 in
theorem small_table : testBlock 14 0 = true := by
  iterate 7 all_goals apply test_join
  all_goals decide +kernel

theorem small_checked (p : 0 < x) (l : x < 16384) :
    test 174 x 200 (251*x) = true := block_bound small_table p (Nat.zero_le _) l

theorem small_hits (p : 0 < x) (l : x < 16384) :
    ∃ i ≤ 174, orbit shortcut i x = 1 := test_hits (small_checked p l)

theorem small_bound (p : 0 < x) (l : x < 16384) (u : orbit shortcut t x = 1)
    (e : ∀ i < t, 1 < orbit shortcut i x) :
    2^t*200 ≤ 3^(oddSteps t x)*(251*x) :=
  test_bound (small_checked p l) u e

end
end ResidueBounds
end ConjectureLab.Collatz

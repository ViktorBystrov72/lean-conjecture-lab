module

public import ConjectureLab.CollatzTransitionForward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# No extra transition survives on a true segment

Only four transitions require this calculation. The time and
depth guesses locate the minimum in a short interval. For each
remaining candidate the suffix and prefix tests are incompatible.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Transitions
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally

variable {i j : Slot} {x a b t : ℕ}

set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
theorem scan_negative : ∀ f ∈ extra, ∀ k : Fin 39, ∀ e : Fin 35,
    scan f k.val e.val = false := by
  decide +kernel

theorem Hop.true_graph (h : Hop 8192 (path x) t i j a b) : entry i j t ∈ entries := by
  by_contra miss
  obtain ⟨k,e,m,pass⟩ := h.minimum miss
  have l : k ≤ t := pass.short
  have lt : k < 39 := Nat.lt_succ_of_le (l.trans (h.short le_rfl))
  have bad : scan (entry i j t) k e = false :=
    scan_negative _ ((h.cases le_rfl).resolve_left miss) ⟨k,lt⟩ ⟨e,pass.stop⟩
  rw [pass.check] at bad
  contradiction

end
end Transitions
end ConjectureLab.Collatz

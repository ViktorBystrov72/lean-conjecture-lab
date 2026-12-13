module

public import ConjectureLab.CollatzTallyWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Thirty-eight consecutive inputs suffice

Check 27 reference phases. The estimate works in the larger
binary graph, with no restriction on the number of rises or on
which move is used at an odd input.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Tally
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation

variable {Y : ℕ → ℕ}

def moveIndex (i : ℕ) := (i+19)%27

def exponent (i : ℕ) : ℕ :=
  let j := moveIndex i
  (27*weight ref j + i*17 + 38*17+1 - (27*weight ref i + j*17))/27

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem certificate :
    ∀ i : Fin 27, Row ref 27 17 8192 38 0 i.val (moveIndex i.val) (exponent i.val) := by
  simp only [Row,exponent,ref]
  decide +kernel

theorem cover_38 (hi : ∀ k < 38, 8192 ≤ Y k)
    (walk : ∀ k < 38, Allowed (Y k) (Y (k+1))) : ∃ j < 38, Visit (Y j) := by
  classical
  have rows (i : ℕ) (li : i < 27) : ∃ j h, Row ref 27 17 8192 38 0 i j h :=
    ⟨_,_,certificate ⟨i,li⟩⟩
  obtain ⟨j,mem⟩ := card_pos.mp (window reference (by decide) (high_ref (by decide)) rows hi walk)
  obtain ⟨lt,hit⟩ := mem_filter.mp mem
  exact ⟨j,mem_range.mp lt,visit_iff.mpr hit⟩

end
end Tally
end ConjectureLab.Collatz

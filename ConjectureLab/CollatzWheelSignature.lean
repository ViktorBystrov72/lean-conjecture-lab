module

public import ConjectureLab.CollatzWheelThresholds
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# One index and eight bits suffice at sharp records

The index minimizes the discrepancy among the nine cuts.
Each count relative to this cut lies in an interval of length
two. The parity data fix the relative counts, and the last
boundary fixes their common offset.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordWheel
open Finset

noncomputable section

open Choices Cuts Partners Savings Markers Separation Tally Transitions Itinerary ReturnRotation


abbrev Signature := Slot × (Fin 8 → Fin 2)

variable {X Y T U : ℕ → ℕ} {p u n w : ℕ}

def discrepancy (X T : ℕ → ℕ) (n : ℕ) (j : Slot) := remainderAt X T n (edge j)

theorem minimum (X T : ℕ → ℕ) (n : ℕ) :
    ∃ i, ∀ j, discrepancy X T n i ≤ discrepancy X T n j := by
  obtain ⟨i,_,e⟩ := exists_min_image univ (discrepancy X T n) univ_nonempty
  exact ⟨i,fun j => e j (mem_univ _)⟩

def signature (X T : ℕ → ℕ) (n : ℕ) : Signature :=
  ⟨(minimum X T n).choose,fun i => ⟨boundary X T n i.castSucc % 2,Nat.mod_lt _ (by decide)⟩⟩

theorem Listing.relative (l : Listing X p u n w T) (s : Sharp p u) (i : Slot) :
    0 ≤ discrepancy X T n i - discrepancy X T n (signature X T n).1 ∧
    discrepancy X T n i - discrepancy X T n (signature X T n).1 < 2 :=
  ⟨sub_nonneg.mpr ((minimum X T n).choose_spec i),
    l.upper s (endpoint i).1 (endpoint _).2⟩

theorem signature_card : Fintype.card Signature = 2304 := by
  simp [Signature,Slot]

end
end RecordWheel
end ConjectureLab.Collatz

module

public import ConjectureLab.CollatzTransitionOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Eighteen possible transitions above a fixed level

For each ordered pair of marks and each gap from 1 to 38,
check the phase equality first, then the two bounds. At the
lower threshold 8192 four extra candidates survive these tests.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Transitions
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally

variable {Y : ℕ → ℕ} {i j : Slot} {a b t M : ℕ}

abbrev Entry := ℕ × ℕ × ℕ × ℕ

def entries : List Entry :=
  [(243,207,24,15),(243,351,28,18),(243,891,33,22),(183,891,31,21),
   (183,669,33,22),(183,335,34,22),(183,189,38,24),(207,189,35,22),
   (351,189,31,19),(351,95,32,19),(891,95,27,15),(669,95,25,14),
   (335,95,24,14),(189,243,25,16),(189,95,20,12),(95,243,24,16),
   (95,183,26,17),(95,207,29,19)]

def extra : List Entry :=
  [(95,351,33,22),(189,183,27,17),(207,95,36,22),(243,669,35,23)]

def entry (i j : Slot) (t : ℕ) : Entry := (word i,word j,t,shift i j t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem graph_check : ∀ i j : Slot, ∀ k : Fin 38,
    Candidate 72000 i j (k.val+1) → entry i j (k.val+1) ∈ entries := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem extra_check : ∀ i j : Slot, ∀ k : Fin 38,
    Candidate 8192 i j (k.val+1) →
    entry i j (k.val+1) ∈ entries ∨ entry i j (k.val+1) ∈ extra := by
  decide +kernel

theorem Hop.graph (h : Hop M Y t i j a b) (le : 72000 ≤ M) : entry i j t ∈ entries := by
  have lt := h.short (by omega)
  have f := graph_check i j ⟨t-1,by have := h.pos; omega⟩
  dsimp only at f
  rw [Nat.sub_add_cancel h.pos] at f
  exact f ((h.lower le).candidate (by decide))

theorem Hop.cases (h : Hop M Y t i j a b) (le : 8192 ≤ M) :
    entry i j t ∈ entries ∨ entry i j t ∈ extra := by
  have lt := h.short le
  have f := extra_check i j ⟨t-1,by have := h.pos; omega⟩
  dsimp only at f
  rw [Nat.sub_add_cancel h.pos] at f
  exact f ((h.lower le).candidate (by decide))

theorem deterministic : ∀ e ∈ entries, ∀ f ∈ entries,
    e.1 = f.1 → e.2.1 = f.2.1 → e = f := by decide +kernel

theorem lengths : ∀ e ∈ entries ++ extra, 20 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 38 := by decide +kernel

theorem Hop.long (h : Hop M Y t i j a b) (le : 8192 ≤ M) : 20 ≤ t :=
  (lengths _ (List.mem_append.mpr (h.cases le))).1

end
end Transitions
end ConjectureLab.Collatz

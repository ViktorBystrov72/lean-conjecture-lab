module

public import ConjectureLab.CollatzCutPhases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An exact minimum above each feasible floor

A survivor belongs to some set above the floor in which every point
has a successor. These include all infinite paths above the floor.
When there is even one such path, a finite ternary boundary supplies
a circuit with no ternary deletions and with the least net rise rate.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Cuts
open Finset

noncomputable section

open Choices

variable {A : ℕ → Prop} {X : ℕ → ℕ} {m x y p i : ℕ}

def Move (x y : ℕ) := Allowed x y ∨ y = x/3

/-- Existence of a forward continuation forever, with either deletion. -/
def Live (m x : ℕ) : Prop :=
  ∃ S : ℕ → Prop, S x ∧ ∀ z, S z → m ≤ z ∧ ∃ w, Move z w ∧ S w

theorem Live.floor (a : Live m x) : m ≤ x := by
  obtain ⟨S, sx, hs⟩ := a
  exact (hs x sx).1

theorem Live.next (a : Live m x) : ∃ y, Move x y ∧ Live m y := by
  obtain ⟨S, sx, hs⟩ := a
  obtain ⟨y, step, sy⟩ := (hs x sx).2
  exact ⟨y, step, S, sy, hs⟩

theorem Live.prepend (a : Live m y) (step : Move x y) (big : m ≤ x) : Live m x := by
  obtain ⟨S, sy, hs⟩ := a
  refine ⟨fun z => z = x ∨ S z, .inl rfl, ?_⟩
  rintro z (rfl | sz)
  · exact ⟨big, y, step, .inr sy⟩
  obtain ⟨le, w, edge, sw⟩ := hs z sz
  exact ⟨le, w, edge, .inr sw⟩

theorem Live.extend (a : Live m x) (le : i ≤ m) : Live i x := by
  obtain ⟨S, sx, hs⟩ := a
  exact ⟨S, sx, fun z sz => ⟨le.trans (hs z sz).1, (hs z sz).2⟩⟩

theorem live_region (pos : 0 < m) (ex : ∃ x, Live m x) : Region (Live m) where
  inhabited := ex
  positive a := pos.trans_le a.floor
  binary a := a.prepend (.inl (.inl rfl)) (a.floor.trans (Nat.div_le_self _ _))
  ternary a := a.prepend (.inr rfl) (a.floor.trans (Nat.div_le_self _ _))
  next a := by
    obtain ⟨y, step, live⟩ := a.next
    rcases step with ((rfl | ⟨odd, rfl⟩) | rfl)
    · exact .inl live
    · exact .inr (.inr ⟨odd, live⟩)
    · exact .inr (.inl live)

theorem live_of_run (high : ∀ i, m ≤ X i) (step : ∀ i, Move (X i) (X (i+1))) (i : ℕ) :
    Live m (X i) := by
  refine ⟨fun z => ∃ j, X j = z, ⟨i, rfl⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact ⟨high j, _, step j, j+1, rfl⟩

theorem Circuit.live (c : Circuit X p) (high : ∀ i, m ≤ X i) (i : ℕ) :
    Live m (X i) := live_of_run high (fun j => .inl (c.edge j)) i

theorem Rim.region (c : Rim (Live m) X p) (pos : 0 < m) : Region (Live m) :=
  live_region pos ⟨_, c.alive 0⟩

theorem Rim.high (c : Rim (Live m) X p) (i : ℕ) : m ≤ X i := (c.alive i).floor

/-- The minimum is a reduced fraction and is attained in the graph
without ternary deletions. -/
theorem floor_optimum (pos : 0 < m) (ex : ∃ x, Live m x) :
    ∃ X p, Rim (Live m) X p ∧ Nat.Coprime p (weight X p) ∧
      ∀ (Y : ℕ → ℕ) q, Circuit Y q → (∀ i, m ≤ Y i) →
        q*weight X p ≤ p*weight Y q := by
  have h := live_region pos ex
  obtain ⟨Y, q, cy⟩ := h.circuit
  exact ⟨Y, q, cy, cy.coprime h, fun _ _ c hi => cy.minimum h c (c.live hi)⟩

theorem live_iff_circuit (pos : 0 < m) :
    (∃ x, Live m x) ↔ ∃ X p, Circuit X p ∧ ∀ i, m ≤ X i := by
  constructor
  · intro ex
    obtain ⟨X, p, c⟩ := (live_region pos ex).circuit
    exact ⟨X, p, c.toCircuit, c.high⟩
  · rintro ⟨X, p, c, hi⟩
    exact ⟨_, c.live hi 0⟩

theorem Rim.monotone {Y : ℕ → ℕ} {q : ℕ}
    (c : Rim (Live i) X p) (cy : Rim (Live m) Y q) (pos : 0 < i) (le : i ≤ m) :
    q * weight X p ≤ p * weight Y q :=
  c.minimum (c.region pos) cy.toCircuit (fun t => (cy.alive t).extend le)

end
end Cuts
end ConjectureLab.Collatz

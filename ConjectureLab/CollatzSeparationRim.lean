module

public import ConjectureLab.CollatzSeparationCone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An intrinsic region and a minimum rate

A finite simple lap with disjoint ternary cylinders is the boundary
circuit of the smallest region containing its vertices. This gives
a minimum rate for paths of positive binary length in the region
whose endpoint is at or above the start.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Separation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers

variable {X Y : ℕ → ℕ} {p u q v x y d t b : ℕ}

/-- Descendants of a vertex from the finite list of positions. -/
def cover (X : ℕ → ℕ) (p x : ℕ) : Prop :=
  ∃ i < p, ∃ a b, x / (2^a*3^b) = X i

theorem cover_eq (pos : 0 < p) : cover X p = cone (roll X p) := by
  funext x
  apply propext
  constructor
  · rintro ⟨i,hi,a,b,e⟩
    exact ⟨i,a,b,by rwa [roll,Nat.mod_eq_of_lt hi]⟩
  · rintro ⟨i,a,b,e⟩
    exact ⟨i%p,Nat.mod_lt _ pos,a,b,e⟩

structure Base (X : ℕ → ℕ) (p u : ℕ) : Prop extends Lap X p u where
  long : 0 < p
  pos : ∀ i < p, 0 < X i
  free : Free X p

theorem cover_member (X : ℕ → ℕ) {i : ℕ} (hi : i < p) : cover X p (X i) :=
  ⟨i,hi,0,0,by simp⟩

theorem Base.region (c : Base X p u) : Region (cover X p) := by
  rw [cover_eq c.long]
  exact Separation.region (roll_circuit c.toLap c.long).edge (fun i => c.pos _ (Nat.mod_lt i c.long))

theorem Base.rim (c : Base X p u) : Rim (cover X p) (roll X p) p := by
  rw [cover_eq c.long]
  have cy := roll_circuit c.toLap c.long
  have h : Clear (roll X p) := c.free.no_third c.long c.pos
  exact ⟨cy,h.leaf cy.edge,h.rule cy.edge,c.free.primitive c.toLap⟩

theorem Base.rate (c : Base X p u) (path : Passage (cover X p) x t d b y) (le : x ≤ y) :
    t*u+p*b ≤ p*d := by
  simpa only [roll_weight c.toLap] using c.rim.rate c.region path le

theorem Base.cofinite (c : Base X p u) :
    ∃ B, ∀ x ≥ B, cover X p x := c.region.cofinite

theorem Base.coprime (c : Base X p u) : Nat.Coprime p u := by
  simpa only [roll_weight c.toLap] using c.rim.coprime c.region

theorem Base.minimal (c : Base X p u) {A : ℕ → Prop} (h : Region A)
    (all : ∀ i < p, A (X i)) {z : ℕ} (hz : cover X p z) : A z := by
  rw [cover_eq c.long] at hz
  exact contained h (fun i => all _ (Nat.mod_lt i c.long)) hz

theorem Base.compare (c : Base X p u) (a : Lap Y q v) (long : 0 < q)
    (all : ∀ i < q, cover X p (Y i)) : q*u ≤ p*v := by
  have h := c.rim.minimum c.region (roll_circuit a long) (fun i => all _ (Nat.mod_lt i long))
  rwa [roll_weight c.toLap,roll_weight a] at h

theorem Base.witness (c : Base X p u) (a : Lap Y q v) (long : 0 < q) (lt : p*v < q*u) :
    ∃ i < q, ¬ cover X p (Y i) := by
  by_contra! all
  exact not_lt_of_ge (c.compare a long all) lt

end
end Separation
end ConjectureLab.Collatz

module

public import ConjectureLab.CollatzContactTiling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An exact sum over time, odd count and unused allowance
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open scoped Classical

def cells (t j h : ℕ) : Finset ℕ :=
  (range (2^t*3^h)).filter fun r => oddSteps t r = j ∧ Pass t h r

def classes (B : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  (range (B+1)).sigma fun j => (range (2*B+1)).sigma fun t => cells t j (B-j)

theorem mem_classes :
    (⟨j,t,x⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ classes B ↔
      j ≤ B ∧ t ≤ 2*B ∧ Tile B t j x := by
  simp only [classes,mem_sigma,mem_range,Nat.lt_succ_iff,cells,mem_filter,Tile,index]

theorem classify :
    (⟨j,t,x⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ classes B ↔
      j ≤ B ∧ ∃ y < 3^B, Path t j x y ∧ Best B y x t j := by
  rw [mem_classes]
  constructor
  · rintro ⟨a,_,l⟩
    exact ⟨a,(tile_iff a).mp l⟩
  rintro ⟨a,y,b,p,w⟩
  exact ⟨a,w.short a,(tile_iff a).mpr ⟨y,b,p,w⟩⟩

theorem class_count (B : ℕ) : (classes B).card = 3^B := by
  refine (card_bij (t := range (3^B))
    (fun q _ => orbit shortcut q.2.1 q.2.2) ?_ ?_ ?_).trans (card_range _)
  · rintro ⟨j,t,x⟩ h
    obtain ⟨_,y,a,p,_⟩ := classify.mp h
    exact mem_range.mpr (p.1.trans_lt a)
  · rintro ⟨j,t,x⟩ v ⟨i,s,z⟩ u e
    obtain ⟨b,y,c,p,w⟩ := classify.mp v
    obtain ⟨a,k,d,q,l⟩ := classify.mp u
    have r : y=k := p.1.symm.trans (e.trans q.1)
    subst k
    obtain ⟨rfl,rfl,rfl⟩ := best_unique p b w q a l
    rfl
  intro y l
  obtain ⟨x,t,j,p,b,w⟩ := best_exists B y
  exact ⟨⟨j,t,x⟩,classify.mpr ⟨b,y,mem_range.mp l,p,w⟩,p.1⟩

/-- A residue belongs to its own period 2^t * 3^(B-j).
The common targets, including zero, have period 3^B. -/
theorem conservation (B : ℕ) :
    ∑ j ∈ range (B+1), ∑ t ∈ range (2*B+1), (cells t j (B-j)).card = 3^B := by
  simpa only [classes,card_sigma] using class_count B

end
end Contacts
end ConjectureLab.Collatz

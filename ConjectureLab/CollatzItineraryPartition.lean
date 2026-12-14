module

public import ConjectureLab.CollatzItineraryTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A row for every point

Use the largest left endpoint below the point. A checked successor
at each internal right endpoint prevents holes.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Itinerary
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions

def UnitAt (x : ℚ) (c : ℕ) : Prop := (c : ℚ) ≤ x ∧ x < (c : ℚ)+1

def Domain (x : ℚ) : Prop := ∃ c ∈ words, UnitAt x c

def Inside (lo hi : Entry → ℚ) (x : ℚ) (e : Entry) : Prop :=
  e ∈ entries ∧ lo e ≤ x ∧ x < hi e

variable {lo hi : Entry → ℚ} {tag : Entry → ℕ} {x y : ℚ} {c d : ℕ} {e g : Entry}

theorem UnitAt.unique (u : UnitAt x c) (v : UnitAt x d) : c = d := by
  have cd : c < d+1 := by exact_mod_cast (u.1.trans_lt v.2)
  have dc : d < c+1 := by exact_mod_cast (v.1.trans_lt u.2)
  omega

theorem Tile.contains (p : Tile tag lo hi) (u : Inside lo hi x e) :
    tag e ∈ words ∧ UnitAt x (tag e) := by
  obtain ⟨m,l,_,r,_⟩ := p.1 _ u.1
  exact ⟨m,l.trans u.2.1,u.2.2.trans_le r⟩

theorem Tile.unique (p : Tile tag lo hi) (u : Inside lo hi x e) (v : Inside lo hi x g) :
    e = g := by
  rcases le_total (lo e) (lo g) with l|l
  · exact p.2.2 _ u.1 _ v.1 l (v.2.1.trans_lt u.2.2)
  · exact (p.2.2 _ v.1 _ u.1 l (u.2.1.trans_lt v.2.2)).symm

theorem Tile.cover (p : Tile tag lo hi) (a : Domain x) : ∃ e, Inside lo hi x e := by
  obtain ⟨c,m,l,r⟩ := a
  obtain ⟨g,mg,bg⟩ := p.2.1 _ m
  let s := entries.toFinset.filter (fun e => lo e ≤ x)
  have gm : g ∈ s := mem_filter.mpr ⟨List.mem_toFinset.mpr mg,bg ▸ l⟩
  obtain ⟨e,me,h⟩ := exists_max_image s lo ⟨g,gm⟩
  obtain ⟨u,v⟩ := mem_filter.mp me
  have q := List.mem_toFinset.mp u
  refine ⟨e,q,v,?_⟩
  obtain ⟨_,_,lt,le,eq|⟨z,mz,eq⟩⟩ := p.1 _ q
  · have small : c < tag e + 1 := by
      exact_mod_cast (bg.symm.le.trans (h g gm)).trans_lt (lt.trans_le le)
    have w : (c : ℚ) ≤ tag e := by exact_mod_cast (show c ≤ tag e by omega)
    rw [eq]
    exact r.trans_le (by linarith)
  · by_contra! bad
    have zm : z ∈ s := mem_filter.mpr ⟨List.mem_toFinset.mpr mz,eq ▸ bad⟩
    exact (not_lt_of_ge (h z zm)) (eq ▸ lt)

def pick (lo hi : Entry → ℚ) (x : ℚ) : Entry := by
  classical
  exact if h : ∃ e, Inside lo hi x e then h.choose else (0,0,0,0)

theorem Tile.picked (p : Tile tag lo hi) (u : Domain x) : Inside lo hi x (pick lo hi x) := by
  rw [pick,dite_eq_left (p.cover u)]
  exact (p.cover u).choose_spec

theorem Tile.select (p : Tile tag lo hi) (u : Inside lo hi x e) : pick lo hi x = e := by
  obtain ⟨m,l⟩ := p.contains u
  exact p.unique (p.picked ⟨_,m,l⟩) u


end
end Itinerary
end ConjectureLab.Collatz

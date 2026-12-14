module

public import ConjectureLab.CollatzCoalescenceLift

/-!
# The minimum odd count for a synchronized interval is computable
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Fusion Finset

variable {L p h x t d : ℕ}

/-- The test covers arbitrarily late meetings as well as early ones. -/
theorem feasible :
    (∃ t x, Run t x L ∧ oddSteps t x ≤ p) ↔ (seeds L (horizon p) p).Nonempty := by
  constructor
  · rintro ⟨t,x,r,b⟩
    obtain ⟨a,v,_⟩ := seed_of_run r b (horizon p)
    exact ⟨a,v⟩
  rintro ⟨a,v⟩
  exact ⟨_,a,settled le_rfl L _ v,seed_count v⟩

theorem possible (L : ℕ) : ∃ p, (seeds L (horizon p) p).Nonempty := by
  obtain ⟨m,_,_,r⟩ := pattern (r:=0) (c:=0) (by decide) L
  exact ⟨_,feasible.mp ⟨_,m,r,le_rfl⟩⟩

def minimum (L : ℕ) := Nat.find (possible L)

theorem minimum_nonempty (L : ℕ) : (seeds L (horizon (minimum L)) (minimum L)).Nonempty :=
  Nat.find_spec (possible L)

theorem minimum_le (r : Run t x L) : minimum L ≤ oddSteps t x :=
  Nat.find_min' (possible L) (feasible.mp ⟨_,_,r,le_rfl⟩)

theorem minimum_cut (L : ℕ) : Cut L (horizon (minimum L)) (minimum L) := by
  have e := settled (p:=minimum L) le_rfl L
  exact ⟨e,fun a v => le_antisymm (seed_count v) (minimum_le (e a v))⟩

theorem Cut.minimum_eq (c : Cut L h p) (a : (seeds L h p).Nonempty) : minimum L = p := by
  obtain ⟨x,b⟩ := a
  obtain ⟨y,v⟩ := minimum_nonempty L
  exact le_antisymm ((minimum_le (c.ready x b)).trans (seed_count b))
    ((c.le ((minimum_cut L).ready _ v)).trans (seed_count v))

theorem Cut.later (c : Cut L h p) (l : h ≤ t) : Cut L t p := by
  have r (x) (v : x ∈ seeds L t p) : Run t x L := by
    have b : x%2^h ∈ seeds L h p := seed_iff.mpr (fun i w =>
      (oddSteps_mono l _).trans ((seeds_mem.mp v).2 i w))
    exact ((c.ready _ b).congr (Nat.mod_mod _ _).symm).next l
  exact ⟨r,fun x v => le_antisymm (seed_count v) (c.le (r x v))⟩

theorem minimum_mono : Monotone minimum := by
  intro L M a
  obtain ⟨x,b⟩ := minimum_nonempty M
  have e := (minimum_cut M).ready x b
  have r : Run (horizon (minimum M)) x L := fun i u => e i (u.trans a)
  exact (minimum_le r).trans (seed_count b)

end ConjectureLab.Collatz.Coalescence

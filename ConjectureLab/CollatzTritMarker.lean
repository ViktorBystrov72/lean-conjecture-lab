module

public import ConjectureLab.CollatzTritStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exact five-place test for the states 2 and 8
-/

@[expose] public section
namespace ConjectureLab.Collatz.LeadTrit

open Filter Finset Delays Rounding

noncomputable section

variable {x y t d s i k m n : ℕ}

def mark (x : ℕ) : Prop :=
  bit x = 1 ∧ bit (orbit shortcut 2 x) = 1 ∧ bit (orbit shortcut 4 x) = 1

theorem pair (p : 0 < x) (b : bit x = 1) (c : bit (orbit shortcut 2 x) = 1) :
    4*orbit shortcut 2 x < 9*place (orbit shortcut 2 x) ∧ 8*place x ≤ 3*x+2 := by
  have hi := (place_bounds p).2
  have lo := two_iff.mp c
  change 2*place (shortcut (shortcut x)) ≤ shortcut (shortcut x) at lo
  change 4*shortcut (shortcut x) < 9*place (shortcut (shortcut x)) ∧ _
  obtain ⟨n,g⟩ := from_two p b
  have h := from_one (show 0 < shortcut x from shortcut_positive p 1) n
  rcases g with ⟨_,e,u⟩|⟨_,e,u⟩
  · have l : place (shortcut x) = place x := by rw [place,u,place]
    rcases h with ⟨_,f,v⟩|⟨_,f,v⟩
    · have r : place (shortcut x) = 3*place (shortcut (shortcut x)) := by
        rw [place,v,pow_succ',place]
      omega
    have r : place (shortcut (shortcut x)) = place (shortcut x) := by rw [place,v,place]
    omega
  have l : place (shortcut x) = 3*place x := by rw [place,u,pow_succ',place]
  rcases h with ⟨_,f,v⟩|⟨_,f,v⟩
  · have r : place (shortcut x) = 3*place (shortcut (shortcut x)) := by
      rw [place,v,pow_succ',place]
    omega
  have r : place (shortcut (shortcut x)) = place (shortcut x) := by rw [place,v,place]
  omega

theorem mark_iff (p : 0 < x) : mark x ↔ x = 2 ∨ x = 8 := by
  constructor
  · rintro ⟨b,c,d⟩
    let y := orbit shortcut 2 x
    have u : 4*y < 9*place y := (pair p b c).1
    have v : 8*place y ≤ 3*y+2 := (pair (shortcut_positive p 2) c d).2
    have l : 2*place y ≤ y := two_iff.mp c
    have r := (place_bounds (shortcut_positive p 2)).2
    change y < 3*place y at r
    have e : y = 2 := by omega
    have a : shortcut (shortcut x) = 2 := e
    by_cases q : shortcut x = 1
    · exact Or.inl (ends_even q)
    have g : 0 < shortcut x := shortcut_positive p 1
    have f := ends_four (by omega : 1 < shortcut x) a
    right
    rw [shortcut] at f
    split at f <;> omega
  rintro (rfl|rfl) <;> exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem reach_iff (p : 0 < x) :
    ReachesOne step x ↔ ∃ i, mark (orbit shortcut i x) := by
  rw [reachesOne_iff_shortcut]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t+1,(mark_iff (shortcut_positive p _)).mpr (Or.inl (by
      rw [shortcut_orbit_add,h]; rfl))⟩
  rintro ⟨i,h⟩
  rcases (mark_iff (shortcut_positive p i)).mp h with a|a
  · exact ⟨i+1,by rw [shortcut_orbit_add,a]; rfl⟩
  exact ⟨i+3,by rw [shortcut_orbit_add,a]; rfl⟩

end
end ConjectureLab.Collatz.LeadTrit

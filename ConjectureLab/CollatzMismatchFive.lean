module

public import ConjectureLab.CollatzMismatchJump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The length five symbol occurs exactly on powers of two
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

theorem Frame.five (f : Frame n p x w j 5) :
    orbit shortcut (j-1) x = 1 := by
  have a := f.positive
  have z := f.stop.picked f.suffix
  have d := f.suffix.length
  have u := f.lower
  have e : orbit shortcut 3 (orbit shortcut (w+j+1-5) (2^w*x)) = 1 := by
    rcases (Palindrome.at5 (shortcut_positive (by positivity) _)).mp z with l|l <;>
      rw [l] <;> rfl
  rw [← shortcut_orbit_add,show w+j+1-5+3=w+(j-1) by omega,
    shortcut_orbit_add,(Partners.halves _ _).1] at e
  exact e

theorem Jump.five (g : Jump x d k) : k=5 ↔ ∃ s, x=2^s := by
  obtain ⟨_,_,_,_,j,h,f,rfl⟩ := g
  constructor
  · rintro rfl
    by_contra! z
    have v := f.clear h (chosen h.pair f.positive) le_rfl z (j-1) (by omega)
    exact v.ne' f.five
  rintro ⟨s,rfl⟩
  exact f.power.2.1

theorem Jump.one (g : Jump x d k) (h : k=5) : orbit shortcut d x = 1 := by
  obtain ⟨s,rfl⟩ := g.five.mp h
  obtain ⟨_,_,_,_,j,_,f,rfl⟩ := g
  exact f.power.2.2

theorem Jump.unit (g : Jump 1 d k) : k=5 ∧ d=2 := by
  obtain ⟨_,_,_,_,j,_,f,rfl⟩ := g
  have h := Frame.power (s:=0) f
  exact ⟨h.2.1,by omega⟩

end
end ConjectureLab.Collatz.Mismatch

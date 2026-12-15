module

public import ConjectureLab.CollatzMismatchArrival
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One deterministic jump to the selected exit with n equal to the current input
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

open ResidueBounds

/-- The first coordinate counts real shortcut steps. The second is the palindrome length. -/
def Jump (x d k : ℕ) : Prop :=
  ∃ p u q v j, Schedule x p u q v ∧ Frame x p x (chooseShift x p u q v) j k ∧ d=j+1

theorem jump_exists (a : 0 < x) : ∃ d k, Jump x d k := by
  obtain ⟨p,u,q,v,h⟩ := schedule x
  obtain ⟨j,k,f⟩ := h.scan a le_rfl
  exact ⟨_,_,p,u,q,v,j,h,f,rfl⟩

theorem Jump.unique (f : Jump x d k) (g : Jump x s i) : d=s ∧ k=i := by
  obtain ⟨_,_,_,_,_,h,l,rfl⟩ := f
  obtain ⟨_,_,_,_,_,b,c,rfl⟩ := g
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h.unique b
  obtain ⟨rfl,rfl⟩ := l.unique c
  exact ⟨rfl,rfl⟩

theorem Jump.bounds (g : Jump x d k) :
    Nat.log 2 x+1 < d ∧ 5 ≤ k ∧ max d k < 64*(span x)^15 := by
  obtain ⟨_,_,_,_,j,h,f,rfl⟩ := g
  have a := f.positive
  have l := (f.stop.picked f.suffix).five_le (shortcut_positive (by positivity) _)
  exact ⟨by have := f.lower; omega,l,
    (max_le (by have := f.time; omega) (f.suffix.length.trans f.time)).trans_lt h.bound⟩

theorem Jump.short (g : Jump x d k) (l : k < 12079) : ReachesOne step x := by
  obtain ⟨_,_,_,_,j,h,f,rfl⟩ := g
  have a := f.positive
  have z := (f.stop.picked f.suffix).reach (shortcut_positive (by positivity) _) l
  obtain ⟨t,_,w⟩ := z
  rw [← shortcut_orbit_add] at w
  exact reachesOne_of_shortcut_meeting (k:=0) (Partners.halves _ x).1.symm
    ((reachesOne_iff_shortcut _).mpr ⟨_,w⟩)

theorem Jump.clear (g : Jump x d k) (a : k ≠ 5) :
    ∀ i < d, 1 < orbit shortcut i x := by
  obtain ⟨_,_,_,_,j,h,f,rfl⟩ := g
  apply f.clear h (chosen h.pair f.positive) le_rfl
  rintro s rfl
  exact a f.power.2.1

theorem Jump.price (g : Jump x d k) :
    phaseOf (orbit shortcut d x)+residue k < errorTerm d x := by
  obtain ⟨p,u,q,v,j,h,f,rfl⟩ := g
  have a := f.positive
  have c := f.stop.drift_eq
  rw [drift_eq (by positivity),Nat.add_assoc,error_step,halves_cost _ a,
    shortcut_orbit_add,(Partners.halves _ _).1] at c
  have r := f.suffix.low
  rw [Nat.add_assoc] at r
  linarith only [c,r,(phase_bounds (by positivity : 0 < 2^chooseShift x p u q v*x)).2]

end
end ConjectureLab.Collatz.Mismatch

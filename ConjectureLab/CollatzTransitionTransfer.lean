module

public import ConjectureLab.CollatzTransitionRealize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Each label in each progression detects the full conjecture

Every positive orbit eventually visits a point prime to three.
Route to such a point after a prescribed first return. In
particular an escaping component, if one exists, has starts in
all the same classes as the component of one.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Transitions
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally

variable {f : Entry} {v x n M : ℕ}

def Selects (f : Entry) (M c B x : ℕ) : Prop :=
  x ≡ c [MOD M] ∧ Uses f x ∧ ∀ l ≤ f.2.2.1, B < orbit shortcut l x

theorem Selects.pos {c B : ℕ} (s : Selects f M c B x) : 0 < x :=
  (Nat.zero_le B).trans_lt (s.2.2 0 (Nat.zero_le _))

theorem unit_later (pn : 0 < n) : ∃ k, ¬3 ∣ orbit shortcut k n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases ev : n%2=0
    · have e : shortcut n=n/2 := ite_eq_left ev
      obtain ⟨k,h⟩ := ih (shortcut n) (by omega) (by omega)
      exact ⟨k+1,h⟩
    · exact ⟨1,unit_target (by simp [oddSteps,ev])⟩

theorem selected_meeting (mem : f ∈ entries) (pm : 0 < M) (c B : ℕ) (pn : 0 < n) :
    ∃ x s k, Selects f M c B x ∧ f.2.2.1 < s ∧ orbit shortcut s x = orbit shortcut k n := by
  obtain ⟨k,u⟩ := unit_later pn
  obtain ⟨s,_,_,l,g⟩ := realize mem pm u B
  obtain ⟨x,e,_,p,h,r⟩ := g c
  exact ⟨x,s,k,⟨e,p,h⟩,l,r.1⟩

theorem selected_iff (mem : f ∈ entries) (pm : 0 < M) (c B : ℕ) :
    CollatzConjecture ↔ ∀ x, Selects f M c B x → ReachesOne step x := by
  constructor
  · exact fun h x s => h x s.pos
  · intro h n pn
    obtain ⟨x,_,_,s,_,e⟩ := selected_meeting mem pm c B pn
    exact reachesOne_of_shortcut_meeting e.symm (h x s)

theorem no_escape_iff (mem : f ∈ entries) (pm : 0 < M) (c B : ℕ) :
    NoEscape ↔ ∀ x, Selects f M c B x → ¬InjectiveOrbit x := by
  constructor
  · exact fun h x s => h x s.pos
  · intro h n pn inj
    obtain ⟨x,s,k,p,_,e⟩ := selected_meeting mem pm c B pn
    apply h x p
    apply (injectiveOrbit_iff_escape _).mpr
    have tail := inj.tail k
    rw [← e] at tail
    intro N
    obtain ⟨u,hi⟩ := (injectiveOrbit_iff_escape _).mp tail N
    refine ⟨s+u,fun t lt => ?_⟩
    have l := hi (t-s) (by omega)
    rwa [← shortcut_orbit_add,Nat.add_sub_of_le (by omega)] at l

theorem selected_one (mem : f ∈ entries) (pm : 0 < M) (c B : ℕ) :
    ∃ x, Selects f M c B x ∧ ReachesOne step x := by
  obtain ⟨x,_,_,s,_,e⟩ := selected_meeting mem pm c B (by decide : 0 < 1)
  exact ⟨x,s,reachesOne_of_shortcut_meeting e ⟨0,rfl⟩⟩

end
end Transitions
end ConjectureLab.Collatz

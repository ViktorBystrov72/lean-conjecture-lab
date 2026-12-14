module

public import ConjectureLab.CollatzStripPlateau
public import ConjectureLab.CollatzTallySection
public import ConjectureLab.CollatzMarkerExamples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Only one exit through displacement 46

The closed-walk rate and the power comparison leave just two pairs.
The small-start descent certificate rules out the equality branches.
The strict return test then identifies the unique exit.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

theorem cycle_floor (pos : 0<p) (py : 3 ≤ y) (g : Path p u y y) :
    24577*2^p ≤ 24577*3^u+u*2^p := by
  have hp : 0<y := by omega
  have miss : ¬ReachesOne step y := by
    intro hit
    obtain ⟨i,e⟩ := (reachesOne_iff_shortcut y).mp hit
    have b := past_one e (Nat.le_mul_of_pos_left i pos)
    rw [Periods.returns_mul g.1] at b
    omega
  have c := segment_charge (k:=p) (m:=8192) (x:=y) (fun i _ => high_miss hp miss i)
  rw [g.1,g.2] at c
  apply Nat.le_of_mul_le_mul_right _ hp
  nlinarith only [c]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem short_table : ∀ p u : Fin 47, u.val < p.val → 17*p.val ≤ 27*u.val →
    3^u.val < 2^p.val → (p.val=27 ∧ u.val=17) ∨ (p.val=46 ∧ u.val=29) := by
  decide +kernel

theorem Strip.short_pair (s : Strip p u x) (lim : p ≤ 46) :
    (p=27 ∧ u=17) ∨ (p=46 ∧ u=29) :=
  short_table ⟨p,by omega⟩ ⟨u,by have := s.less; omega⟩ s.less s.rate s.gap

theorem short_strict (g : Sink p u x) (lim : p ≤ 46) : Down p u x := by
  refine g.kind.resolve_right (fun h => ?_)
  obtain ⟨y,o,c⟩ := h.at_five
  have a := cycle_floor g.member.time (by omega : 3 ≤ y) c
  rcases g.member.short_pair lim with (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> revert a <;> decide

theorem short_exit (g : Sink p u x) (lim : p ≤ 46) : p=27 ∧ u=17 ∧ x=47 := by
  obtain ⟨_,_,_,a⟩ := (short_strict g lim).returns
  have r : Record p u := by
    rcases g.member.short_pair lim with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact record_27
    · exact record_iff.mpr (by decide +kernel)
  obtain ⟨e,f,b,_⟩ := first_records lim r a
  exact ⟨e,f,b⟩

end
end PrefixForest
end ConjectureLab.Collatz

module

public import ConjectureLab.CollatzWheelTransitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The required schedules along a hypothetical escape

The finite set of schedules applies to the closed track. Only
the part through the odd departure point has to agree with the
actual shortcut path. A decoded candidate need not be feasible.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordWheel
open Finset

noncomputable section

open Choices Cuts Partners Savings Markers Separation Tally Transitions Itinerary ReturnRotation


variable {x p u k d y : ℕ}

theorem all_schedules (px : 0 < x) (inj : InjectiveOrbit x) (B : ℕ) :
    ∃ Q, ∀ p u, Q < p → Sharp p u →
      ∃ t k d y i, Last p u (path x t) ∧ Return p u (path x t) k d y ∧
        (∀ j ≤ p, B < track (path x t) k j) ∧ i < p ∧ Visit (track (path x t) k i) ∧
        timetable (fromTime (roll (track (path x t) k) p) i) p ∈ alternatives p u := by
  obtain ⟨q,f⟩ := all_records px inj B
  refine ⟨q+27,fun p u lt s => ?_⟩
  obtain ⟨t,k,d,y,last,a,high⟩ := f p u (by omega) s.toRecord
  obtain ⟨i,b,v,c⟩ := schedules a.lap s (by omega)
  exact ⟨t,k,d,y,i,last,a,high,b,v,c⟩

/-- No data about an integer trajectory enter this example. -/
def exampleKey : Signature := ⟨1,fun j => if j.val<2 then 0 else 1⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem example_words :
    readWord exampleKey 2 1 0=207 ∧ readWord exampleKey 2 1 1=95 ∧
    readTime exampleKey 2 1 0=0 ∧ readTime exampleKey 2 1 1=36 ∧
    (∀ e ∈ entries, e.1=207 → e.2.1≠95) := by decide +kernel

end
end RecordWheel
end ConjectureLab.Collatz

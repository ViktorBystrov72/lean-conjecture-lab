module

public import ConjectureLab.CollatzRouteScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A tail from a unit at the uniform inverse clock
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Partners Positions Fusion

variable {d r s z u X L D B T : ℕ}

open Frontier

theorem higher_of_first (p : Fusion.First t d y z) : Higher t d y z := by
  refine ⟨p.1,?_⟩
  intro i hi
  have l : oddSteps i y ≤ d := by rw [← p.1.2]; exact oddSteps_mono hi.le y
  rw [← Periods.expand]
  exact p.2.2 _ (by omega)

theorem cut_to_unit (h : Tight (d+1) t) (p : ¬3 ∣ z) :
    ∃ y, ¬3 ∣ y ∧ Near t d y z := by
  obtain ⟨x,g,a⟩ := h z p
  obtain ⟨i,j,e,f⟩ := oddSteps_suffix (show d ≤ oddSteps t x by rw [g.2]; omega)
  have k := oddSteps_add i j x
  rw [← e,g.2,f] at k
  have u := unit_target (t := i) (x := x) (by omega)
  have q : Near (i+j) (d+1) x z := by rw [← e]; exact ⟨g,a⟩
  have v := q.suffix
  rw [f] at v
  exact ⟨_,scale_unit u i,e.symm ▸ v.pad i⟩

theorem unit_tail (h : Tight (d+1) t) (p : ¬3 ∣ z) :
    ∃ y, ¬3 ∣ y ∧ Higher (t+2) d y z := by
  obtain ⟨y,g,q⟩ := cut_to_unit h (scale_unit p 2)
  exact ⟨_,g,higher_of_first (q.first (by omega) le_rfl)⟩

theorem tails :
    ∃ K : ℕ, ∀ {d t z : ℕ}, K+Routing.clock d ≤ t → ¬3 ∣ z →
      ∃ y, ¬3 ∣ y ∧ Higher t d y z := by
  obtain ⟨K,h⟩ := tight_uniform
  refine ⟨K+4,?_⟩
  intro d t z l p
  have q := unit_tail (h (by omega : 0 < d+1)
    (show K+Routing.clock (d+1) ≤ t-2 by unfold Routing.clock at *; omega)) p
  rwa [Nat.sub_add_cancel (by omega)] at q

end
end ConjectureLab.Collatz.Route

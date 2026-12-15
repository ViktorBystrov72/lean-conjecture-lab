module

public import ConjectureLab.CollatzIncrementPlateau
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing infinitely many strict decreases at finite depths
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem decreases_iff : CollatzConjecture ↔
    ∀ D, ∃ d ≥ D, maximum (d+1) < maximum d := by
  constructor
  · intro h D
    by_contra! a
    apply (plateau_iff.mpr ⟨D,?_⟩) h
    intro d l
    induction d, l using Nat.le_induction with
    | base => rfl
    | succ i b ih => exact (le_antisymm (maximum_steps (Nat.le_succ i)) (a i b)).trans ih
  intro a
  by_contra h
  obtain ⟨D,f⟩ := plateau_iff.mp h
  obtain ⟨d,b,e⟩ := a D
  exact e.ne ((f _ (by omega)).trans (f d b).symm)

theorem vanishes_iff :
    CollatzConjecture ↔ Tendsto maximum atTop (nhds 0) := by
  rw [small_iff]
  constructor
  · intro h
    apply tendsto_order.mpr
    refine ⟨fun a p => Eventually.of_forall fun d => p.trans (maximum_pos d),?_⟩
    intro a p
    obtain ⟨D,t⟩ := h a p
    filter_upwards [eventually_ge_atTop D] with d l
    exact (maximum_steps l).trans_lt t
  exact fun h c p => (h.eventually (gt_mem_nhds p)).exists

/-- All starts producing a fixed positive rate on the tail really miss one. -/
theorem persistent_source (p : 0 < lasting x) :
    3145728 ≤ x ∧ ¬ReachesOne step x := by
  obtain ⟨l,o,b,_⟩ := lasting_pos.mp p
  have f : ¬ReachesOne step x := fun h => l.ne' (odd_bottom o b h)
  exact ⟨Rounding.misses (t := 0) (by omega) f,f⟩

end
end ConjectureLab.Collatz.Increments

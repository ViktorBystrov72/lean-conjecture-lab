module

public import ConjectureLab.CollatzIncrementExits
public import ConjectureLab.CollatzInverseMassTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two residue classes suffice for the diagonal cycle test
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

def crest (z : ℕ) : Prop := z%18=2 ∨ z%18=8

theorem Top.residue (c : Top n p N) : crest N := by
  have b := c.bound _ (c.lap.after c.at_top)
  have m := c.positive
  have e : N%2=0 := by
    by_contra h
    rw [shortcut,ite_eq_right h] at b
    omega
  obtain ⟨x,h,g⟩ := c.lap.parent c.at_top
  have l := c.bound _ h
  have u := c.lap.unit_three h
  unfold crest
  rw [shortcut] at g
  split at g <;> omega

theorem top_exists (a : z ∈ periodicPoints) (m : 0 < z) : ∃ p N, Top z p N := by
  obtain ⟨p,_,c⟩ := has_circuit a
  have h := (first_iff_lap z p).mp ⟨m,c.pos,c.path.1,c.least⟩
  obtain ⟨N,b,e⟩ := exists_max_image (vertices z p) id ⟨z,h.start⟩
  exact ⟨p,N,h,b,e⟩

theorem Top.flag (c : Top n p N) (l : 2 < n) : 3/7 < diagonal N := by
  have h := c.bound _ c.lap.start
  have u := c.lap.unit_three c.at_top
  rw [diag_eq u,lt_div_iff₀ (unit_pos u)]
  linarith only [c.detect (by omega) c.at_top (le_refl N)]

theorem crest_test : (∃ z > 2, z ∈ periodicPoints) ↔
    ∃ z > 2, crest z ∧ 3/7 < diagonal z := by
  constructor
  · rintro ⟨z,h,a⟩
    obtain ⟨p,N,b⟩ := top_exists a (by omega)
    exact ⟨N,h.trans_le (b.bound _ b.lap.start),b.residue,b.flag h⟩
  rintro ⟨z,l,_,e⟩
  exact ⟨z,l,diag_cycle e⟩

theorem diag_limit (c : CollatzConjecture) : Tendsto diagonal atTop (nhds 0) := by
  have h := (collatz_iff_mass.mp c).1
  refine tendsto_order.mpr ⟨fun a l => Eventually.of_forall fun z =>
    l.trans_le (diag_nonneg z),?_⟩
  intro a l
  obtain ⟨B,b⟩ := h a l
  filter_upwards [eventually_ge_atTop B] with z e
  by_cases u : 3 ∣ z
  · rwa [diagonal,ite_eq_left u]
  exact (diag_upper u).trans_lt (b z e u trivial)

end
end ConjectureLab.Collatz.Increments

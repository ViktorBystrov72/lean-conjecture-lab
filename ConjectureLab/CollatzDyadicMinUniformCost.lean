module

public import ConjectureLab.CollatzDyadicMinExact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The least denominator that works simultaneously for every input
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open SlopeLaw

/-- Maximum excess of the minimizing clock over the fastest clock. -/
def precision (d : ℕ) := (units d).sup fun v => clock d v - Savings.cost d v

theorem precision_le (h : 0 < d) : precision d ≤ 3*d := by
  apply Finset.sup_le
  intro v u
  have a := (code_bounds h u).2.1
  obtain ⟨x,q⟩ := Savings.cost_spec d (mem_filter.mp u).2
  have b := q.2.symm.trans_le (oddSteps_le _ _)
  omega

theorem realizes_cost (h : 0 < d) (u : v ∈ units d) :
    ∃ n, 0 < n ∧ Read d n (Savings.cost d v) (anchor d v) := by
  have p := anchor_unit h (mem_filter.mp u).2
  have e : anchor d v ≡ v [MOD 3^d] := by
    have l := mem_range.mp (mem_filter.mp u).1
    exact (anchor_mod l).trans (Nat.mod_eq_of_lt l).symm
  obtain ⟨x,a⟩ := Savings.cost_spec d p
  rw [cost_congr p (mem_filter.mp u).2 e] at a
  exact ⟨x,path_positive p a,image_of_path a,anchor_odd d v⟩

theorem uniform (h : 0 < d) :
    (∀ n, 0 < n → Exact d n k) ↔ precision d ≤ k := by
  constructor
  · intro all
    apply Finset.sup_le
    intro v u
    obtain ⟨x,p,r⟩ := realizes_cost h u
    have e := (denominator h p r).mp (all x p)
    rw [anchor_mod (mem_range.mp (mem_filter.mp u).1)] at e
    exact Nat.sub_le_iff_le_add.mpr e
  intro b n p
  obtain ⟨t,z,r⟩ := read_exists p d
  have u := r.unit p h
  have a := unit_residue h u
  have e : clock d (z%3^d) - Savings.cost d (z%3^d) ≤ precision d :=
    le_sup (f := fun v => clock d v - Savings.cost d v) a
  rw [cost_congr (mem_filter.mp a).2 u (Nat.mod_modEq z _)] at e
  have g := Savings.cost_le (path_to_odd p r.1 r.2)
  exact (denominator h p r).mpr (by omega)

end
end ConjectureLab.Collatz.DyadicMin

module

public import ConjectureLab.CollatzHarmonicLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Reindexing the odd targets by starts

The normalization uses the target itself. Each odd target in
the block contributes its largest inverse slope divided by
that target, without a further division by the block length.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace OddMass
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

open Classical in
def source (d y : ℕ) : ℕ := Nat.find (show ∃ x, y ∈ block d → Chosen d x y by
  by_cases h : y ∈ block d
  · obtain ⟨x,a⟩ := chosen_exists h
    exact ⟨x,fun _ => a⟩
  · exact ⟨0,fun e => (h e).elim⟩)

theorem source_chosen (h : y ∈ block d) : Chosen d (source d y) y := by
  classical
  unfold source
  exact Nat.find_spec (p := fun x => y ∈ block d → Chosen d x y) _ h

theorem source_inj (d : ℕ) : Set.InjOn (source d) ↑(block d) := by
  intro y hy z hz e
  have a := source_chosen hy
  rw [e] at a
  exact a.target (source_chosen hz)

theorem active_iff : Active d x ↔ x ∈ (block d).image (source d) := by
  constructor
  · rintro ⟨y,a⟩
    exact mem_image.mpr ⟨y,a.mem,(source_chosen a.mem).start a⟩
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact ⟨y,source_chosen hy⟩

open Classical in
def term (d x : ℕ) : ℝ := if Active d x then weight d x else 0

def row (d : ℕ) := ∑ y ∈ block d, best y d / (y:ℝ)

theorem term_nonneg (d x : ℕ) : 0 ≤ term d x := by
  unfold term
  split
  · exact weight_nonneg _ _
  · exact le_rfl

theorem term_le (d x : ℕ) : term d x ≤ envelope x := by
  classical
  by_cases a : Active d x
  · have h : Eligible x := ⟨d,a⟩
    rw [term,ite_eq_left a,envelope,ite_eq_left h]
    exact weight_le h.pos _
  rw [term,ite_eq_right a]
  exact envelope_nonneg _

theorem term_sum (d : ℕ) : Summable (term d) :=
  Summable.of_nonneg_of_le (term_nonneg d) (term_le d) envelope_summable

theorem row_eq (d : ℕ) : row d = ∑' x, term d x := by
  classical
  rw [tsum_eq_sum (s := (block d).image (source d)) (fun x hx => by
    rw [term,ite_eq_right (mt active_iff.mp hx)]),sum_image (source_inj d),row]
  apply sum_congr rfl
  intro y h
  have a := source_chosen h
  rw [term,ite_eq_left (show Active d (source d y) from ⟨y,a⟩),a.weight_eq]

end
end OddMass
end ConjectureLab.Collatz

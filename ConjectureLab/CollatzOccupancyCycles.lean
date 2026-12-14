module

public import ConjectureLab.CollatzOccupancyBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A single convergent sum over all periodic points

The set of all periodic points is invariant and the shortcut
map is injective there. The same bound works for any number
of disjoint infinite paths forming a track.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Occupancy

noncomputable section

open Finset Filter Descent Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}

open Periods

variable {U : Set ℕ} {g : ℕ → ℝ}

theorem bill_sum (b : ∀ k, block (bill U) k ≤ g k) (h : Summable g) :
    Summable (bill U) ∧ ∑' x, bill U x ≤ ∑' k, g k := by
  have a := bill_nonneg U
  refine ⟨(dyadic_iff a).mpr (Summable.of_nonneg_of_le (block_nonneg a) b h),?_⟩
  simpa only [bill_zero,zero_add] using dyadic_bound a b h

theorem track_count (t : Track U) (s : ↑S ⊆ U) (a : Inside B k S) :
    S.card ≤ capacity k := by
  let H := k*(k+3)
  refine capacity_bound (H := H) (by unfold H long; omega) a ?_
  intro x hx y hy e
  exact (t.iterate H).2 (s hx) (s hy) (congrArg Prod.fst e)

theorem track_block (t : Track U) (k : ℕ) : block (bill U) k ≤ density k :=
  (bill_bound U k).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (track_count t (portion_sub U k) (portion_inside U k))) (normal_pos k).le)

theorem track_sum (t : Track U) :
    Summable (bill U) ∧ ∑' x, bill U x ≤ ∑' k, density k :=
  bill_sum (track_block t) density_summable

theorem cycles_sum :
    Summable (bill periodicPoints) ∧ ∑' x, bill periodicPoints x ≤ ∑' k, density k :=
  track_sum periodic_track

end
end Occupancy
end ConjectureLab.Collatz

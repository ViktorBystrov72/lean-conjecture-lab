module

public import ConjectureLab.CollatzOccupancyTimes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Cover a binary interval by regular words and contractions

For a loss class j, the time i must not exceed the binary
length k. The sum of sizes is an upper bound even when
a start belongs to more than one class.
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

theorem irregular (h : ¬ regular (barrier n) k x) :
    ∃ j ∈ range (k+1), n ≤ j ∧ ∃ i ∈ times k j, i ≤ k ∧ Band i j x := by
  rw [regular,not_and_or] at h
  rcases h with h|h
  · obtain ⟨j,l,b⟩ := small_band (lt_of_not_ge h)
    have := b.short
    exact ⟨j,mem_range.mpr (by omega),l,k,mem_insert_self ..,le_rfl,b⟩
  obtain ⟨i,g,r⟩ := low_hit k x
  rw [r,not_le] at h
  have u : Peaks.slope i x < barrier n := lt_of_le_of_lt
    (le_mul_of_one_le_right (Peaks.slope_pos _ _).le
      (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))) h
  obtain ⟨j,l,b⟩ := small_band u
  have := b.short
  exact ⟨j,mem_range.mpr (by omega),l,i,early b g h,g,b⟩

open Classical

def piece (S : Finset ℕ) (k i j : ℕ) := S.filter fun x => i ≤ k ∧ Band i j x
def mainPart (S : Finset ℕ) (n k : ℕ) := S.filter (regular (barrier n) k)
def losses (n k : ℕ) := (range (k+1)).filter fun j => n ≤ j

theorem cover (S : Finset ℕ) (n k : ℕ) :
    S ⊆ mainPart S n k ∪ (losses n k).biUnion
      (fun j => (times k j).biUnion fun i => piece S k i j) := by
  intro x hx
  by_cases h : regular (barrier n) k x
  · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
  obtain ⟨j,l,b,i,a,g,w⟩ := irregular h
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨j,mem_filter.mpr ⟨l,b⟩,mem_biUnion.mpr ⟨i,a,mem_filter.mpr ⟨hx,g,w⟩⟩⟩)

theorem count_cover (S : Finset ℕ) (n k : ℕ) :
    (S.card:ℝ) ≤ (mainPart S n k).card +
      ∑ j ∈ losses n k, ∑ i ∈ times k j, ((piece S k i j).card:ℝ) := by
  have e := (card_le_card (cover S n k)).trans (card_union_le _ _)
  have a : S.card ≤ (mainPart S n k).card +
      ∑ j ∈ losses n k, ∑ i ∈ times k j, (piece S k i j).card :=
    e.trans (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun j _ =>
      card_biUnion_le)) _)
  exact_mod_cast a

end
end Occupancy
end ConjectureLab.Collatz

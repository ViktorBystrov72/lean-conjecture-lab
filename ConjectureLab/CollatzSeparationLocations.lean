module

public import ConjectureLab.CollatzSeparationEarliest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The exact positions of earlier hits

At each intermediate position of a record return, a hit for a
shorter threshold, a local crossing and the initial value as a
ternary prefix of the current vertex are equivalent. It suffices
to test the depths from zero through q at position q.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Separation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers

variable {p u x k l y q v a : ℕ}

theorem track_over (px : 0 < x) (pos : 0 < q) (e : track x k q / 3^a = x) :
    ∃ v, v+a = weight (track x k) q ∧ 3^v < 2^q ∧ Over q v x := by
  rw [track_weight]
  rcases le_or_gt q k with le|gt
  · rw [track_first _ _ le] at e
    rw [min_eq_left le]
    exact short_over (t := q) (r := 0) (a := a) pos px (by simpa using e)
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le gt.le
    rw [track_last,Nat.div_div_eq_div_mul] at e
    rw [min_eq_right gt.le]
    exact short_over pos px e

theorem location (r : Record p u) (h : Return p u x k l y) (pos : 0 < q) (lt : q < p) :
    (∃ a, track x k q / 3^a = x) ↔ ∃ v, 3^v < 2^q ∧ Over q v x := by
  constructor
  · rintro ⟨a,e⟩
    obtain ⟨v,_,low,o⟩ := track_over (by have := h.odd; omega) pos e
    exact ⟨v,low,o⟩
  · rintro ⟨v,low,o⟩
    obtain ⟨_,_,_,b⟩ := (prior_down h.down r lt low o).returns
    exact earlier_head b (earlier_true h b (r.shorter lt low)).le

theorem earlier_return (r : Record p u) (h : Return p u x k l y)
    (pos : 0 < q) (lt : q < p) :
    (∃ a, track x k q / 3^a = x) ↔ ∃ v t j z, 3^v < 2^q ∧ Return q v x t j z := by
  rw [location r h pos lt]
  constructor
  · rintro ⟨v,low,o⟩
    obtain ⟨t,j,z,b⟩ := (prior_down h.down r lt low o).returns
    exact ⟨v,t,j,z,low,b⟩
  · exact fun ⟨v,_,_,_,low,b⟩ => ⟨v,low,b.down.over⟩

def cleanCheck (p x k : ℕ) : Bool :=
  decide (∀ q < p, 0 < q → ∀ a < q+1, track x k q / 3^a ≠ x)

theorem clean_check (px : 0 < x) : cleanCheck p x k = true ↔ Clean p x k := by
  simp only [cleanCheck,decide_eq_true_eq]
  constructor
  · intro h q pos lt a e
    have le : weight (track x k) q ≤ q := by
      rw [track_weight]
      exact (oddSteps_le _ _).trans (min_le_left _ _)
    obtain ⟨v,num,_⟩ := track_over px pos e
    exact h _ lt pos a (by omega) e
  · exact fun f q lt pos a _ => f q pos lt a

theorem free_check (r : Record p u) (h : Return p u x k l y) :
    cleanCheck p x k = true ↔ Free (track x k) p :=
  (clean_check (by have := h.odd; omega)).trans (clean_iff r h)

end
end Separation
end ConjectureLab.Collatz

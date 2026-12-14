module

public import ConjectureLab.CollatzItineraryComplexity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Intervals for prescribed strings

Start with a unit interval. Intersect with the scaled interval of
the remaining labels at each step. The resulting endpoints are
always different, though the interval can be empty.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Itinerary
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions

inductive Cell : ℕ → List ℕ → ℚ → ℚ → Prop
  | single {c : ℕ} (m : c ∈ words) : Cell c [] c (c+1)
  | extend {e : Entry} {w : List ℕ} {l r : ℚ} (m : e ∈ entries)
      (tail : Cell e.2.1 w l r) :
      Cell e.1 (e.2.1 :: w) (max e.1 (l/scale e)) (min (e.1+1 : ℚ) (r/scale e))

variable {w : List ℕ} {l r x : ℚ} {n c : ℕ}

theorem Cell.bounds (h : Cell c w l r) : c ∈ words ∧ (c:ℚ) ≤ l ∧ r ≤ (c:ℚ)+1 := by
  cases h with
  | single m => exact ⟨m,le_rfl,le_rfl⟩
  | extend m _ => exact ⟨(tile_forward.1 _ m).1,le_max_left _ _,min_le_left _ _⟩

theorem Cell.grid (h : Cell c w l r) : Grid (24*w.length) l ∧ Grid (24*w.length) r := by
  induction h with
  | single m =>
    rw [← Nat.cast_add_one]
    exact ⟨grid_nat _ _,grid_nat _ _⟩
  | @extend e w l r m _ ih =>
    rw [List.length_cons]
    have p := (exponents e m).2.2
    constructor
    · rcases max_choice (e.1:ℚ) (l/scale e) with h|h <;> rw [h]
      · exact grid_nat _ _
      · exact (ih.1.pull e).extend (by omega)
    · rcases min_choice (e.1+1:ℚ) (r/scale e) with h|h <;> rw [h]
      · rw [← Nat.cast_add_one]
        exact grid_nat _ _
      · exact (ih.2.pull e).extend (by omega)

theorem Cell.distinct (h : Cell c w l r) : l ≠ r := by
  induction h with
  | single => linarith
  | @extend e w l r m tail ih =>
    obtain ⟨p,b⟩ := small_words _ (tile_forward.1 _ m).1
    rcases max_choice (e.1:ℚ) (l/scale e) with h|h <;>
      rcases min_choice (e.1+1:ℚ) (r/scale e) with g|g <;> rw [h,g]
    · linarith
    · exact (tail.grid.2.avoids m p (Nat.lt_of_succ_lt b)).symm
    · rw [← Nat.cast_add_one]
      exact tail.grid.1.avoids m (by omega) b
    · exact fun eq => ih ((div_left_inj₀ (scale_pos e).ne').mp eq)

theorem Cell.read (h : Cell c w l r) (a : l ≤ x) (b : x < r) :
    Domain x ∧ route (w.length+1) x = c :: w := by
  induction h generalizing x with
  | @single c m =>
    have d : Domain x := ⟨_,m,a,b⟩
    exact ⟨d,congrArg (· :: []) ((label_spec d).2.unique (show UnitAt x c from ⟨a,b⟩))⟩
  | @extend e w l r m tail ih =>
    rw [max_le_iff,div_le_iff₀ (scale_pos e),mul_comm] at a
    rw [lt_min_iff,lt_div_iff₀ (scale_pos e),mul_comm] at b
    have f : UnitAt x e.1 := ⟨a.1,b.1⟩
    have g : UnitAt (scale e*x) e.2.1 :=
      ⟨tail.bounds.2.1.trans a.2,b.2.trans_le tail.bounds.2.2⟩
    have u := in_row m f g
    refine ⟨⟨_,(tile_forward.1 _ m).1,f⟩,?_⟩
    rw [List.length_cons,route,u.move_eq,(ih a.2 b.2).2,label,u.row_eq]

theorem route_cell (u : Domain x) (n : ℕ) :
    ∃ l r, Cell (label x) (route n (move x)) l r ∧ l ≤ x ∧ x < r := by
  induction n generalizing x with
  | zero =>
    obtain ⟨m,l,r⟩ := label_spec u
    exact ⟨_,_,.single m,l,r⟩
  | succ n ih =>
    obtain ⟨l,r,h,a,b⟩ := ih u.move_mem
    rw [route,next_label u]
    rw [next_label u] at h
    refine ⟨_,_,.extend (onRow u).1 h,max_le (label_spec u).2.1 ?_,
      lt_min (label_spec u).2.2 ?_⟩
    · rw [div_le_iff₀ (scale_pos _),mul_comm]
      exact a
    · rw [lt_div_iff₀ (scale_pos _),mul_comm]
      exact b


end
end Itinerary
end ConjectureLab.Collatz

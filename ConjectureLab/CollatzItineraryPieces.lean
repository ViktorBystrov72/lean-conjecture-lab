module

public import ConjectureLab.CollatzItineraryBoundaries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# When an interval crosses a cut

Labels distinguish the initial intervals. Two labels distinguish the
rows. Between points on one row the remaining cuts pull back exactly.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Itinerary
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions

def Clear (n : ℕ) (x y : ℚ) : Prop := ∀ z ∈ cuts n, z ≤ y → z ≤ x

variable {x y : ℚ} {n : ℕ} {e : Entry}

theorem label_clear (u : Domain x) (v : Domain y) (h : label x = label y) :
    Clear 1 x y := by
  intro z m l
  rw [cuts_one] at m
  obtain ⟨c,_,rfl⟩ := mem_starts.mp m
  have lt : c < label y+1 := by exact_mod_cast l.trans_lt (label_spec v).2.2
  have sl : c ≤ label x := by omega
  exact (show (c:ℚ) ≤ label x by exact_mod_cast sl).trans (label_spec u).2.1

theorem Clear.label_eq (h : Clear (n+1) x y) (u : Domain x) (v : Domain y) (l : x ≤ y) :
    label x = label y := by
  obtain ⟨m,a,b⟩ := label_spec v
  have r := h _ (starts_sub n (mem_starts.mpr ⟨_,m,rfl⟩)) a
  exact (label_spec u).2.unique ⟨r,l.trans_lt b⟩

theorem Clear.row_eq (h : Clear (n+2) x y) (v : Domain y) (l : x ≤ y) :
    row x = row y := by
  obtain ⟨m,a,b⟩ := onRow v
  exact Inside.row_eq ⟨m,h _ (left_cut m n) a,l.trans_lt b⟩

theorem move_le (l : x ≤ y) (r : row x = row y) : move x ≤ move y := by
  rw [move,move,r]
  exact mul_le_mul_of_nonneg_left l (scale_pos _).le

theorem Clear.next (h : Clear (n+2) x y) (u : Domain x) (v : Domain y) (l : x ≤ y) :
    Clear (n+1) (move x) (move y) := by
  have r := h.row_eq v l
  have a := onRow u
  rw [r] at a
  intro z m b
  by_contra! lt
  rw [a.move_eq] at lt
  have inZ : Inside imageLeft imageRight z (row y) :=
    ⟨a.1,a.forward.2.1.trans lt.le,b.trans_lt (onRow v).forward.2.2⟩
  have w : undo z = z/scale (row y) := by rw [undo,tile_backward.select inZ]
  have le : undo z ≤ y := by
    rw [w,div_le_iff₀ (scale_pos _),mul_comm]
    exact b
  have q := h _ (by rw [cuts]; exact mem_union_right _ (mem_image_of_mem undo m)) le
  rw [w,div_le_iff₀ (scale_pos _),mul_comm] at q
  exact lt.not_ge q

theorem clear_of_next (u : Domain x) (v : Domain y) (r : row x = row y)
    (h : Clear n (move x) (move y)) : Clear (n+1) x y := by
  intro z m l
  rw [cuts,mem_union] at m
  rcases m with t|t
  · exact label_clear u v (congrArg Prod.fst r) _ (cuts_one.symm ▸ t) l
  · obtain ⟨w,m,rfl⟩ := mem_image.mp t
    by_contra! lt
    have a := onRow u
    rw [r] at a
    have iz : Inside left right (undo w) (row y) :=
      ⟨a.1,a.2.1.trans lt.le,l.trans_lt (onRow v).2.2⟩
    have le := move_le l iz.row_eq
    have gt : move x < move (undo w) := by
      rw [a.move_eq,iz.move_eq]
      exact mul_lt_mul_of_pos_left lt (scale_pos _)
    rw [move_undo (mem_cuts m).1] at le gt
    exact gt.not_ge (h _ m le)


end
end Itinerary
end ConjectureLab.Collatz

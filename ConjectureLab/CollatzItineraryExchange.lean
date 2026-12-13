module

public import ConjectureLab.CollatzItineraryPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The limiting exchange of intervals

On each row the exact rational multiplier maps the source piece
onto its image piece. Two successive labels identify the row.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Itinerary
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions

def row := pick left right

def label (x : ℚ) := (row x).1

def move (x : ℚ) := scale (row x)*x

def undo (y : ℚ) := y/scale (pick imageLeft imageRight y)

variable {x y : ℚ} {e : Entry} {c : ℕ}

theorem onRow (u : Domain x) : Inside left right x (row x) := tile_forward.picked u

theorem label_spec (u : Domain x) : label x ∈ words ∧ UnitAt x (label x) :=
  tile_forward.contains (onRow u)

theorem in_row (m : e ∈ entries) (u : UnitAt x e.1) (v : UnitAt (scale e*x) e.2.1) :
    Inside left right x e := by
  refine ⟨m,max_le u.1 ?_,lt_min u.2 ?_⟩
  · rw [div_le_iff₀ (scale_pos e),mul_comm]
    exact v.1
  · rw [lt_div_iff₀ (scale_pos e),mul_comm]
    exact v.2

theorem Inside.forward (u : Inside left right x e) :
    Inside imageLeft imageRight (scale e*x) e :=
  ⟨u.1, mul_le_mul_of_nonneg_left u.2.1 (scale_pos e).le,
    mul_lt_mul_of_pos_left u.2.2 (scale_pos e)⟩

theorem Inside.backward (u : Inside imageLeft imageRight y e) :
    Inside left right (y/scale e) e := by
  refine ⟨u.1,?_,?_⟩
  · rw [le_div_iff₀ (scale_pos e),mul_comm]
    exact u.2.1
  · rw [div_lt_iff₀ (scale_pos e),mul_comm]
    exact u.2.2

theorem Inside.row_eq (u : Inside left right x e) : row x = e := tile_forward.select u

theorem Inside.move_eq (u : Inside left right x e) : move x = scale e*x := by
  rw [move,u.row_eq]

theorem move_spec (u : Domain x) : (row x).2.1 ∈ words ∧ UnitAt (move x) (row x).2.1 :=
  tile_backward.contains (onRow u).forward

theorem Domain.move_mem (u : Domain x) : Domain (move x) := ⟨_,move_spec u⟩

theorem next_label (u : Domain x) : label (move x) = (row x).2.1 :=
  (label_spec u.move_mem).2.unique (move_spec u).2

theorem undo_move (u : Domain x) : undo (move x) = x := by
  rw [undo,move,tile_backward.select (onRow u).forward,mul_div_cancel_left₀ _ (scale_pos _).ne']

theorem undo_spec (v : Domain y) :
    Inside left right (undo y) (pick imageLeft imageRight y) :=
  (tile_backward.picked v).backward

theorem Domain.undo_mem (v : Domain y) : Domain (undo y) :=
  ⟨_,tile_forward.contains (undo_spec v)⟩

theorem move_undo (v : Domain y) : move (undo y) = y := by
  rw [(undo_spec v).move_eq,undo,mul_div_cancel₀ _ (scale_pos _).ne']

theorem row_unique (u : Domain x) (v : Domain y) (a : label x = label y)
    (b : label (move x) = label (move y)) : row x = row y :=
  deterministic _ (onRow u).1 _ (onRow v).1 a (by rwa [next_label u,next_label v] at b)

theorem left_inside (m : e ∈ entries) : Inside left right (left e) e :=
  ⟨m,le_rfl,(tile_forward.1 _ m).2.2.1⟩

theorem left_domain (m : e ∈ entries) : Domain (left e) :=
  ⟨_,tile_forward.contains (left_inside m)⟩


end
end Itinerary
end ConjectureLab.Collatz

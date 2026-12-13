module

public import ConjectureLab.CollatzTransitionTransfer
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two partitions of the same nine intervals

Intersect each source interval with the preimage of its target
under the multiplier of that row. Check the endpoints in both
directions using exact rational arithmetic.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Itinerary
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions

def scale (e : Entry) : ℚ := 3^e.2.2.2 / 2^e.2.2.1

def left (e : Entry) : ℚ := max e.1 ((e.2.1 : ℚ) / scale e)

def right (e : Entry) : ℚ := min (e.1+1 : ℚ) ((e.2.1+1 : ℚ) / scale e)

def imageLeft (e : Entry) := scale e * left e

def imageRight (e : Entry) := scale e * right e

def Tile (tag : Entry → ℕ) (lo hi : Entry → ℚ) : Prop :=
  (∀ e ∈ entries, tag e ∈ words ∧ (tag e : ℚ) ≤ lo e ∧ lo e < hi e ∧
    hi e ≤ (tag e : ℚ)+1 ∧
    (hi e = (tag e : ℚ)+1 ∨ ∃ g ∈ entries, hi e = lo g)) ∧
  (∀ c ∈ words, ∃ e ∈ entries, lo e = (c : ℚ)) ∧
  (∀ e ∈ entries, ∀ g ∈ entries, lo e ≤ lo g → lo g < hi e → e = g)

theorem scale_pos (e : Entry) : 0 < scale e := by
  unfold scale
  positivity

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem tile_forward : Tile (·.1) left right := by
  unfold Tile
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem tile_backward : Tile (·.2.1) imageLeft imageRight := by
  unfold Tile
  decide +kernel


end
end Itinerary
end ConjectureLab.Collatz

module

public import ConjectureLab.CollatzRouteAtom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stopping before the remaining valuation falls below a full width
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

def skip (h : ℕ) : List Bool → ℕ
  | [] => 0
  | c :: w => if 164 ≤ h then 1 + skip (h-span c) w else 0

theorem skipped (h : ℕ) (w : List Bool) :
    skip h w ≤ w.length ∧ width (w.take (skip h w)) ≤ h ∧
      (skip h w < w.length → h < width (w.take (skip h w))+164) := by
  induction w generalizing h with
  | nil => simp [skip,width]
  | cons c w ih =>
    have := span_hi c
    rw [skip,List.length_cons]
    split
    · rw [add_comm 1,List.take_succ_cons,width]
      specialize ih (h-span c)
      omega
    simp only [List.take_zero,width]
    omega

theorem skip_le (h : ℕ) (w : List Bool) : 162*skip h w ≤ h := by
  have := skipped h w
  have a := (width_bounds (w.take (skip h w))).1
  rw [List.length_take,min_eq_left this.1] at a
  exact a.trans this.2.1

theorem skip_append (h : ℕ) (w : List Bool) (l : skip h w < w.length) (v : List Bool) :
    skip h (w++v) = skip h w := by
  induction w generalizing h with
  | nil => simp [skip] at l
  | cons c w ih =>
    rw [List.cons_append,skip,skip]
    rw [skip,List.length_cons] at l
    split
    · rename_i p
      simp only [p,↓reduceIte] at l
      rw [ih _ (by omega)]
    rfl

theorem skip_prefix (l : i < w.length) :
    skip h (w++v) = i ↔ skip h w = i := by
  by_cases q : skip h w < w.length
  · rw [skip_append _ _ q]
  have z : w.length ≤ skip h (w++v) := by
    clear l
    induction w generalizing h with
    | nil => exact Nat.zero_le _
    | cons c w ih =>
      rw [skip,List.length_cons] at q
      rw [List.cons_append,skip,List.length_cons]
      split
      · rename_i p
        simp only [p,↓reduceIte] at q
        have := ih (h := h-span c) (by omega)
        omega
      rename_i p
      simp only [p,↓reduceIte] at q
      omega
  omega

def chunk (h : ℕ) (w : List Bool) := skip h w + readout h

theorem chunk_pos (h : ℕ) (w : List Bool) : 0 < chunk h w := by
  have := readout_min h
  unfold chunk
  omega

theorem chunk_prefix (l : i ≤ w.length) :
    chunk h (w++v) = i ↔ chunk h w = i := by
  have q := readout_min h
  by_cases r : skip h w < w.length
  · rw [chunk,chunk,skip_append _ _ r]
  by_cases u : chunk h (w++v) = i
  · have e := (skip_prefix (h := h) (v := v) (i := skip h (w++v)) (w := w)
      (by unfold chunk at u; omega)).mp rfl
    unfold chunk at *
    omega
  unfold chunk at *
  omega

end
end ConjectureLab.Collatz.Route

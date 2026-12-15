module

public import ConjectureLab.CollatzRouteStop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A chunk fits in half a slice and always contains a nonzero carry
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

theorem log_estimate (h : ℕ) : 64 * readout h ≤ h + 1024 := by
  have a : ∀ i : ℕ, 10 ≤ i → 64*i ≤ 2^i := by
    intro i p
    induction i, p using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  by_cases l : 10 ≤ h.log2
  · have z : h ≠ 0 := by rintro rfl; exact (by decide : ¬10 ≤ Nat.log2 0) l
    have := (a _ l).trans (Nat.log2_self_le z)
    unfold readout
    omega
  unfold readout
  omega

theorem short_chunk (p : 128 ≤ m) (l : h ≤ 10*m) (w : List Bool) :
    chunk h w ≤ m/2 := by
  have := log_estimate h
  have := skip_le h w
  unfold chunk
  omega

theorem room (p : 128 ≤ m) (l : n ≤ 2*m) (u : m/2 ≤ w.length) (x : ℕ) :
    chunk (height n x) w ≤ w.length :=
  (short_chunk p (by have := height_le n x; omega) w).trans u

theorem chunk_width (l : chunk h w ≤ w.length) :
    h < width (w.take (chunk h w)) := by
  have q := readout_min h
  unfold chunk at l ⊢
  rw [List.take_add,width_append]
  have v := (width_bounds ((w.drop (skip h w)).take (readout h))).1
  rw [List.length_take,List.length_drop,min_eq_left (by omega)] at v
  have := (skipped h w).2.2 (by omega)
  omega

def hits (n x : ℕ) (w : List Bool) := marks (digits n x w)

theorem hits_append (n x : ℕ) (w v : List Bool) :
    hits n x (w++v) = hits n x w + hits (n-w.length) (ancestor n x w) v := by
  rw [hits,digits_append,marks_add]
  rfl

def first (n x : ℕ) (w : List Bool) := w.take (chunk (height n x) w)

theorem first_marked (g : x ∈ active b n) (l : chunk (height n x) w ≤ w.length) :
    1 ≤ hits n x (first n x w) :=
  mark_present g (chunk_width l)

theorem chunk_marked (g : x ∈ active b n) (l : chunk (height n x) w ≤ w.length) :
    1 ≤ hits n x w := by
  apply (first_marked g l).trans
  have := hits_append n x (first n x w) (w.drop (chunk (height n x) w))
  rw [show first n x w ++ _ = w from List.take_append_drop _ _] at this
  omega

end
end ConjectureLab.Collatz.Route

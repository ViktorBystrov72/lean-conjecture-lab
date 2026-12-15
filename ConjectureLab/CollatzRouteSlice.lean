module

public import ConjectureLab.CollatzRouteDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterating the stop until the recorded prefix covers a prescribed length
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

variable {r : ℕ}

structure Slice (b m r n k : ℕ) : Prop where
  large : 128 ≤ m
  depth : b+k ≤ n
  top : n ≤ 2*m
  space : 0 < r → r+m/2 ≤ k

theorem full_slice (l : 128 ≤ m) (s : b ≤ m) : Slice b m (m/2) (2*m) m :=
  ⟨l,by omega,le_rfl,by omega⟩

theorem Slice.length (s : Slice b m r n k) : r ≤ k := by
  by_cases p : 0 < r
  · exact (Nat.le_add_right _ _).trans (s.space p)
  omega

theorem Slice.fits (s : Slice b m r n k) (p : 0 < r) (x : ℕ) :
    Route.fits (height n x) k := by
  intro w hw
  have f := s.space p
  have := s.top
  exact (short_chunk s.large (by have := height_le n x; omega) w).trans (by omega)

theorem Slice.rest (s : Slice b m r n k) (l : j ≤ k) :
    Slice b m (r-j) (n-j) (k-j) := by
  have := s.depth
  have := s.top
  refine ⟨s.large,by omega,by omega,?_⟩
  intro h
  have := s.space (by omega)
  omega

def charge (r n x : ℕ) (w : List Bool) : ℕ :=
  if 0 < r then
    let j := chunk (height n x) w
    readout (height n x) +
      charge (r-j) (n-j) (ancestor n x (w.take j)) (w.drop j)
  else 0
termination_by r
decreasing_by have := chunk_pos (height n x) w; omega

theorem no_charge (n x : ℕ) (w : List Bool) : charge 0 n x w = 0 := by
  rw [charge]
  simp

theorem charge_add (p : 0 < r) (e : chunk (height n x) w = w.length) (v : List Bool) :
    charge r n x (w++v) = readout (height n x) +
      charge (r-w.length) (n-w.length) (ancestor n x w) v := by
  have f : chunk (height n x) (w++v) = w.length := (chunk_prefix le_rfl).mpr e
  rw [charge]
  simp only [p,↓reduceIte,f,List.take_left,List.drop_left]

theorem positive_charge (p : 0 < r) (n x : ℕ) (w : List Bool) :
    0 < charge r n x w := by
  rw [charge]
  simp only [p,↓reduceIte]
  have := readout_min (height n x)
  omega

theorem split_word (l : chunk (height n x) w ≤ w.length) :
    ∃ u v : List Bool, w = u++v ∧ chunk (height n x) u = u.length := by
  let i := chunk (height n x) w
  refine ⟨w.take i,w.drop i,(List.take_append_drop ..).symm,?_⟩
  have t : (w.take i).length = i := by rw [List.length_take,min_eq_left l]
  rw [t,← chunk_prefix (v := w.drop i) t.ge,List.take_append_drop]

end
end ConjectureLab.Collatz.Route

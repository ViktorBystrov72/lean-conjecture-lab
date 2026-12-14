module

public import ConjectureLab.CollatzPeakPrefixes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Largest slope, age and origin

The age is the elapsed shortcut time from the selected source.
These three functions are used at positive targets in the allowed
set. We give them arbitrary default values elsewhere.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Peaks

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints Periods

variable {S : Set ℕ}

open scoped Classical

def origin (S : Set ℕ) (y : ℕ) : ℕ :=
  if h : ∃ x t, Winner S y x t then h.choose else y

def age (S : Set ℕ) (y : ℕ) : ℕ :=
  if h : ∃ t, Winner S y (origin S y) t then h.choose else 0

def value (S : Set ℕ) (y : ℕ) : ℝ := slope (age S y) (origin S y)

theorem selected (py : 0 < y) (hy : y ∈ S) :
    Winner S y (origin S y) (age S y) := by
  have h := winner_exists py hy
  have e : ∃ t, Winner S y (origin S y) t := by
    rw [origin,dite_eq_left h]
    exact h.choose_spec
  rw [age,dite_eq_left e]
  exact e.choose_spec

theorem value_pos (S : Set ℕ) (y : ℕ) : 0 < value S y := slope_pos _ _

theorem value_one (py : 0 < y) (hy : y ∈ S) : 1 ≤ value S y :=
  (selected py hy).one hy

theorem value_bound (py : 0 < y) (hy : y ∈ S) :
    value S y * origin S y ≤ (y : ℝ) := slope_bound (selected py hy).hit

theorem value_le (py : 0 < y) (hy : y ∈ S) : value S y ≤ (y : ℝ) := by
  have p := source_pos py (selected py hy).hit
  exact (le_mul_of_one_le_right (value_pos _ _).le
    (show (1:ℝ) ≤ origin S y by exact_mod_cast p)).trans (value_bound py hy)

theorem origin_le (py : 0 < y) (hy : y ∈ S) : origin S y ≤ y :=
  small_source (selected py hy).hit (value_one py hy)

theorem age_eq (py : 0 < y) (hy : y ∈ S) (a : Peak S y x t) :
    age S y = t := ((selected py hy).labels a).1

theorem value_eq (py : 0 < y) (hy : y ∈ S) (a : Peak S y x t) :
    value S y = slope t x := (selected py hy).equal a

theorem value_extend (px : 0 < x) (hx : x ∈ S) (hy : y ∈ S)
    (h : orbit shortcut k x = y) : value S x * slope k x ≤ value S y :=
  (selected px hx).extend (selected (h ▸ shortcut_positive px k) hy).toPeak h

end
end Peaks
end ConjectureLab.Collatz

module

public import ConjectureLab.CollatzMidpointTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The largest slope to a fixed target

A later visit from the same source always loses to the first visit.
The bound on source size and the strict inequality are valid for
positive targets even if they lie on a cycle.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Peaks

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints Periods

def slope (t x : ℕ) : ℝ := gain t (oddSteps t x)

theorem slope_pos (t x : ℕ) : 0 < slope t x := gain_pos _ _

@[simp] theorem slope_zero (x : ℕ) : slope 0 x = 1 := by simp [slope,oddSteps,gain]

theorem slope_add (t k x : ℕ) :
    slope (t+k) x = slope t x * slope k (orbit shortcut t x) := by
  rw [slope,oddSteps_add,gain_add]
  rfl

theorem slope_bound (h : orbit shortcut t x = y) : slope t x * x ≤ (y : ℝ) :=
  gain_bound (show Path t (oddSteps t x) x y from ⟨h,rfl⟩)

theorem source_pos (py : 0 < y) (h : orbit shortcut t x = y) : 0 < x := by
  apply pos_of_image (d := oddSteps t x)
  rw [image_of_path (show Path t (oddSteps t x) x y from ⟨h,rfl⟩)]
  exact Nat.mul_pos (Nat.two_pow_pos _) py

theorem small_source (h : orbit shortcut t x = y) (one : 1 ≤ slope t x) : x ≤ y := by
  have s := slope_bound h
  have a : (x:ℝ) ≤ y := (le_mul_of_one_le_left (by positivity) one).trans s
  exact_mod_cast a

theorem loop_lt (py : 0 < y) (l : 0 < t) (h : orbit shortcut t y = y) :
    slope t y < 1 := by
  rw [slope,gain,div_lt_one (by positivity)]
  exact_mod_cast cycle_strict_slope py l h

theorem later_lt (py : 0 < y) (a : orbit shortcut i x = y)
    (b : orbit shortcut j x = y) (l : i < j) : slope j x < slope i x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l.le
  rw [shortcut_orbit_add,a] at b
  rw [slope_add,a]
  exact mul_lt_of_lt_one_right (slope_pos _ _) (loop_lt py (by omega) b)

theorem first_max (py : 0 < y) (h : First y i x) (a : orbit shortcut t x = y) :
    slope t x ≤ slope i x := by
  rcases lt_trichotomy t i with l | e | l
  · exact (h.2 _ l a).elim
  · rw [e]
  exact (later_lt py h.1 a l).le

theorem first_exists (h : ∃ t, orbit shortcut t x = y) : ∃ i, First y i x := by
  classical
  exact ⟨Nat.find h,Nat.find_spec h,fun _ l => Nat.find_min h l⟩

end
end Peaks
end ConjectureLab.Collatz

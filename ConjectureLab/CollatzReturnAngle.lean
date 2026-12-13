module

public import ConjectureLab.CollatzReturnClock
import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The irrational angle and the accumulated displacement

Take logarithms to base 2^27/3^17. The model translates by
one irrational angle. A true string of returns has a further
nonnegative displacement given by its gain.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ReturnRotation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions Itinerary

def width := Real.log (radix:ℝ)
def angle := Real.log (stride:ℝ) / width
def phaseAt (x : ℕ) := Real.log (location x:ℝ) / width
def driftAt (t x : ℕ) := Real.log (gain t x) / width

variable {x t n j : ℕ}

theorem width_pos : 0 < width := Real.log_pos (by exact_mod_cast radix_one)

theorem angle_pos : 0 < angle :=
  div_pos (Real.log_pos (by exact_mod_cast factors.1)) width_pos

theorem angle_lt : angle < 1 := by
  rw [angle,div_lt_one width_pos]
  exact Real.log_lt_log (by exact_mod_cast stride_pos) (by exact_mod_cast factors.2)

theorem angle_ne (p : 0 < n) (j : ℕ) : (n:ℝ)*angle ≠ j := by
  intro eq
  rw [angle,← mul_div_assoc,div_eq_iff width_pos.ne',width,radix,stride] at eq
  push_cast at eq
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at eq
  apply Separation.nonzero (p := 19*n+27*j) (by omega) (12*n+17*j)
  unfold Separation.drift
  push_cast at eq ⊢
  linarith

theorem phase_range (m : Visit x) : 0 ≤ phaseAt x ∧ phaseAt x < 1 := by
  obtain ⟨l,r⟩ := location_band m
  have a : 1 ≤ (location x:ℝ) := by exact_mod_cast l
  exact ⟨div_nonneg (Real.log_nonneg a) width_pos.le,
    (div_lt_one width_pos).mpr (Real.log_lt_log (zero_lt_one.trans_le a) (by exact_mod_cast r))⟩

theorem drift_nonneg (p : 0 < x) (t : ℕ) : 0 ≤ driftAt t x :=
  div_nonneg (Real.log_nonneg (gain_one p t)) width_pos.le

theorem Marked.equation (m : Marked x) (n : ℕ) :
    (wraps n x:ℝ) + phaseAt (state n x) = n*angle + phaseAt x + driftAt (ticks n x) x := by
  have rx : (0:ℝ) < radix := by exact_mod_cast radix_pos
  have sx : (0:ℝ) < stride := by exact_mod_cast stride_pos
  have lx : (0:ℝ) < location x := by exact_mod_cast zero_lt_one.trans_le (location_band m.hit).1
  have ly : (0:ℝ) < location (state n x) := by
    exact_mod_cast zero_lt_one.trans_le (location_band (m.iterate n).hit).1
  have eq := congrArg Real.log (m.cumulative n)
  rw [Real.log_mul (by positivity) ly.ne',Real.log_mul (by positivity) (gain_pos m.pos _).ne',
    Real.log_mul (by positivity) lx.ne',Real.log_pow,Real.log_pow] at eq
  unfold phaseAt angle driftAt
  field_simp [width_pos.ne']
  unfold width
  linarith only [eq]

theorem Marked.wrap_formula (m : Marked x) (n : ℕ) :
    wraps n x = ⌊n*angle + phaseAt x + driftAt (ticks n x) x⌋₊ := by
  rw [← m.equation]
  obtain ⟨l,r⟩ := phase_range (m.iterate n).hit
  rw [add_comm,Nat.floor_add_natCast l,Nat.floor_eq_zero.mpr r,zero_add]


end
end ReturnRotation
end ConjectureLab.Collatz

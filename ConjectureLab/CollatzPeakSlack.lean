module

public import ConjectureLab.CollatzPeakRecords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Logarithmic gain over a transported path

A strict improvement compares slopes only. Changing to a smaller
source with exactly the same labels is a tie. Summing the improvements
over one lap recovers the logarithmic gap of the lap.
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

open Markers (Record)
open RecordSteps (Neighbor)

def slack (S : Set ℕ) (x k : ℕ) : ℝ :=
  Real.log (value S (orbit shortcut k x)) - Real.log (value S x) - Real.log (slope k x)

def Break (S : Set ℕ) (x : ℕ) : Prop := 0 < slack S x 1

theorem log_slope (x k : ℕ) : Real.log (slope k x) = -gap k (oddSteps k x) := by
  rw [slope,gain,Real.log_div (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,gap]
  ring

theorem slack_eq (h : orbit shortcut k x = y) (S : Set ℕ) :
    slack S x k = Real.log (value S y) - Real.log (value S x * slope k x) := by
  rw [slack,h,Real.log_mul (value_pos _ _).ne' (slope_pos _ _).ne']
  ring

theorem slack_nonneg (px : 0 < x) (hx : x ∈ S) (hy : y ∈ S)
    (h : orbit shortcut k x = y) : 0 ≤ slack S x k := by
  rw [slack_eq h]
  exact sub_nonneg.mpr (Real.log_le_log (mul_pos (value_pos _ _) (slope_pos _ _))
    (value_extend px hx hy h))

theorem slack_zero (S : Set ℕ) (h : orbit shortcut k x = y) :
    slack S x k = 0 ↔ value S x * slope k x = value S y := by
  rw [slack_eq h,sub_eq_zero,eq_comm,
    Real.log_injOn_pos.eq_iff (mul_pos (value_pos _ _) (slope_pos _ _)) (value_pos _ _)]

theorem slack_add (S : Set ℕ) (x k l : ℕ) :
    slack S x (k+l) = slack S x k + slack S (orbit shortcut k x) l := by
  rw [slack,slack,slack,shortcut_orbit_add,slope_add,
    Real.log_mul (slope_pos _ _).ne' (slope_pos _ _).ne']
  ring

theorem slack_lap (S : Set ℕ) (h : orbit shortcut p x = x) :
    slack S x p = gap p (oddSteps p x) := by
  rw [slack,h,log_slope]
  ring

theorem slack_labels (h : orbit shortcut k x = y) (S : Set ℕ) :
    slack S x k =
      gap (age S x+k) (oddSteps (age S x) (origin S x)+oddSteps k x)
        - gap (age S y) (oddSteps (age S y) (origin S y)) := by
  rw [slack,h,value,value,log_slope,log_slope,log_slope]
  unfold gap
  push_cast
  ring

theorem break_iff (S : Set ℕ) (x : ℕ) :
    Break S x ↔ value S x * slope 1 x < value S (shortcut x) := by
  rw [Break,slack_eq (show orbit shortcut 1 x = shortcut x from rfl),
    sub_pos,Real.log_lt_log_iff (mul_pos (value_pos _ _) (slope_pos _ _)) (value_pos _ _)]

end
end Peaks
end ConjectureLab.Collatz

module

public import ConjectureLab.CollatzFluxSupply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Transport along a shortcut path

The mass at time t is a product of two reciprocal heights.
Both factors converge to the same balance weight, including
on repeating orbits.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Flux

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints Periods

variable {H : ℕ} {A : Finset ℕ}

open Peaks

variable {F G : ℕ → ℝ} {α β : ℝ}

def carried (t x : ℕ) := Peaks.slope t x ^ 2 * supply (orbit shortcut t x)

@[simp] theorem carried_start (x : ℕ) : carried 0 x = supply x := by
  simp [carried,orbit]

theorem carried_nonneg (t x : ℕ) : 0 ≤ carried t x :=
  mul_nonneg (sq_nonneg _) (supply_nonneg _)

theorem carried_pos (hx : 0 < x) (t : ℕ) : 0 < carried t x :=
  mul_pos (pow_pos (slope_pos _ _) _) (supply_pos (shortcut_positive hx _))

theorem carried_next (hx : 0 < x) (t : ℕ) :
    carried (t+1) x = discount (orbit shortcut t x) * carried t x := by
  have h := supply_pos (shortcut_positive hx t)
  rw [carried,carried,slope_add,shortcut_orbit_add,discount]
  change (_ * _) ^ 2 * supply (shortcut _) = _
  field_simp

theorem carried_strict (hx : 0 < x) : StrictAnti (fun t => carried t x) := by
  refine strictAnti_nat_of_succ_lt fun t => ?_
  rw [carried_next hx]
  exact mul_lt_of_lt_one_left (carried_pos hx t) (discount_lt _)

theorem carried_limit (hx : 0 < x) :
    Tendsto (fun t => carried t x) atTop (nhds (survival x ^ 2)) := by
  rw [sq]
  apply ((OddMass.height_limit hx).mul (survival_limit x)).congr'
  refine Eventually.of_forall fun t => ?_
  simp only [Partners.height,adjusted,carried,Peaks.slope,InverseMass.gain,supply,div_eq_mul_inv,mul_inv,inv_inv]
  ring

def full (y : ℕ) : ℝ := Peaks.top y ^ 2 * supply y

@[simp] theorem full_zero : full 0 = 0 := by simp [full]

theorem full_pos (hy : 0 < y) : 0 < full y :=
  mul_pos (pow_pos (value_pos _ _) _) (supply_pos hy)

theorem full_nonneg (y : ℕ) : 0 ≤ full y := mul_nonneg (sq_nonneg _) (supply_nonneg _)

theorem upper (hy : 0 < y) (h : orbit shortcut t x = y) : carried t x ≤ full y := by
  rw [carried,h,full]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (slope_pos _ _).le ((chosen hy).upper (Set.mem_univ _) h) _)
    (supply_nonneg _)

theorem full_eq (hy : 0 < y) (h : Peak Set.univ y x t) : full y = carried t x := by
  rw [full,Peaks.top,value_eq hy (Set.mem_univ _) h,carried,h.hit]

theorem full_origin (hy : 0 < y) : full y = carried (clock y) (root y) :=
  full_eq hy (chosen hy).toPeak

end
end Flux
end ConjectureLab.Collatz

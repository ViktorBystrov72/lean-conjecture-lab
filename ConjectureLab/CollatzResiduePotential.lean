module

public import ConjectureLab.CollatzDelayRounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A summable bound for the correction left by a backward shift
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ResidueBounds

noncomputable section

open Finset Filter Partners Savings InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

/-- Transport the lower endpoint 2 backwards along an odd edge,
keeping at least 2. An even edge simply doubles it. -/
def back (c : ℝ) := max 2 ((2*c-1)/3)

/-- Amount by which the odd inverse fell short of 2. -/
def charge (c : ℝ) := max 0 ((7-2*c)/3)

def potential (c : ℝ) := 27/(2*c+4)

theorem charge_nonneg (c : ℝ) : 0 ≤ charge c := le_max_left _ _

theorem charge_le (h : 2 ≤ c) : charge c ≤ 1 :=
  max_le (by norm_num) (by linarith only [h])

theorem charge_anti : Antitone charge :=
  fun _ _ l => max_le_max le_rfl (by linarith only [l])

theorem back_mono : Monotone back :=
  fun _ _ l => max_le_max le_rfl (by linarith only [l])

theorem back_floor (c : ℝ) : 2 ≤ back c := le_max_left _ _

theorem balance (c : ℝ) : (2*c-1)/3 = back c - charge c := by
  unfold back charge
  rcases le_total (2*c) 7 with l|l
  · rw [max_eq_left (by linarith only [l]),max_eq_right (by linarith only [l])]
    ring
  rw [max_eq_right (by linarith only [l]),max_eq_left (by linarith only [l])]
  ring

theorem polynomial (h : 2 ≤ c) :
    0 ≤ 16*c^3-89*c^2+107*c+50 := by
  have a : 0 ≤ 16*(c-2)*(c-3)^2 :=
    mul_nonneg (by linarith only [h]) (sq_nonneg _)
  linarith only [a,sq_nonneg (6*(c-3)+5/12),sq_nonneg (c-3)]

/-- The excess pays for the clipped part of the odd inverse. -/
theorem two_branch (h : 2 ≤ c) :
    potential (2*c) + potential (back c) + charge c ≤ 2*potential c := by
  have p : 0 < c := by linarith only [h]
  unfold back charge potential
  rcases le_total (2*c) 7 with l|l
  · rw [max_eq_left (by linarith only [l]),max_eq_right (by linarith only [l])]
    field_simp
    linarith only [polynomial h]
  rw [max_eq_right (by linarith only [l]),max_eq_left (by linarith only [l]),add_zero,
    show 2*((2*c-1)/3)+4 = (4*c+10)/3 by ring]
  field_simp
  linarith only [h]

end
end ResidueBounds
end ConjectureLab.Collatz

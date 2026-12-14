module

public import ConjectureLab.CollatzOccupancyTranslation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Words with a terminal bound and a moving lower barrier

The order of the running minimum exceeds the terminal order
by theta/8. A barrier proportional to (k+1)⁻² therefore costs
a factor (k+1)^(theta/4).
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Occupancy

noncomputable section

open Finset Filter Descent Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}

def regular (c : ℝ) (k x : ℕ) : Prop :=
  c ≤ Peaks.slope k x ∧ c ≤ low k x * ((k:ℝ)+1)^2

def weight (k : ℕ) := poly (1/4) k
def normal (k : ℕ) := weight k / rate^k

theorem weight_pos (k : ℕ) : 0 < weight k := poly_pos _ _
theorem normal_pos (k : ℕ) : 0 < normal k := div_pos (weight_pos k) (pow_pos rate_pos _)

theorem difference : above - below = critical/8 := by unfold above below; ring

theorem regular.value_bound (p : 0 < c) (e : regular c k x) :
    weight k * c^above ≤ poly power k * value k x := by
  have a := rpow_le_rpow p.le e.1 below_pos.le
  have b := rpow_le_rpow p.le e.2 (show 0 ≤ above-below by
    linarith only [below_lt,above_gt])
  have h := mul_le_mul a b (by positivity)
    (rpow_nonneg (Peaks.slope_pos k x).le below)
  rw [← rpow_add p,add_sub_cancel,mul_rpow (low_pos k x).le (by positivity),
    ← rpow_two ((k:ℝ)+1), ← rpow_mul (by positivity), ← mul_assoc] at h
  refine (mul_le_mul_of_nonneg_left h (weight_pos k).le).trans_eq ?_
  rw [mul_left_comm,weight,poly,← rpow_add (by positivity),difference,
    show (1:ℝ)/4+2*(critical/8) = power by unfold power; ring, mul_comm]
  rw [value,mix,difference,poly]

theorem regular_card (p : 0 < c) (a : Inside B k S) (h : ∀ x ∈ S, regular c k x) :
    normal k * S.card ≤ term k / c^above := by
  have f := sum_le_sum (s := S) fun x hx => regular.value_bound p (h x hx)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at f
  have b := f.trans (mul_le_mul_of_nonneg_left a.total (poly_pos power k).le)
  rw [normal,term,moment,le_div_iff₀ (by positivity)]
  have d := rate_pos
  field_simp
  linarith only [b]

end
end Occupancy
end ConjectureLab.Collatz

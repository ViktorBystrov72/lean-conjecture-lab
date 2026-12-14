module

public import ConjectureLab.CollatzOccupancyReserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Charging the mixed moment to a single decrease

The coefficient of the current cost is chosen to cancel
the cost at the next time exactly.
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

def credit (k : ℕ) := bank k - discount *
  (moment above below k + (multiplier - 1)*cost above rate k)

theorem credit_nonneg (k : ℕ) : 0 ≤ credit k := by
  have c := (cost_pos rate_pos above k).le
  have e := cost_le_moment above k
  have d := discount_pos.le
  have f := moment_mono below_lt.le above k
  have h := mul_le_mul_of_nonneg_right fee_discount (moment_nonneg above critical k)
  rw [credit,bank_eq]
  linarith only [h,mul_le_mul_of_nonneg_left f d,
    mul_le_mul_of_nonneg_left e (fee_pos critical_pos.le above_gt).le,
    mul_le_mul_of_nonneg_left e (mul_nonneg d (sub_nonneg.mpr multiplier_ge))]

theorem credit_bound (k : ℕ) :
    credit k ≤ profileConstant above / √((k:ℝ)+1) := by
  refine le_trans ?_ (moment_bound above_gt above_two k)
  rw [credit,bank_eq]
  have p := (cost_pos rate_pos above k).le
  exact (sub_le_self _ (mul_nonneg discount_pos.le (add_nonneg (moment_nonneg _ _ _)
    (mul_nonneg (sub_nonneg.mpr multiplier_ge) p)))).trans
      (sub_le_self _ (mul_nonneg (fee_pos critical_pos.le above_gt).le p))

theorem credit_step (k : ℕ) :
    (discount * gain) * moment above below k ≤ credit k - credit (k+1) := by
  have b := bank_step k
  rw [← discount_eq] at b
  rw [credit,credit]
  linarith only [b,mul_le_mul_of_nonneg_left (moment_step k) discount_pos.le,
    mul_nonneg discount_pos.le (cost_pos rate_pos above k).le]

end
end Occupancy
end ConjectureLab.Collatz

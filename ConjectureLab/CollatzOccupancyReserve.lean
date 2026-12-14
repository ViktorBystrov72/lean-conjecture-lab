module

public import ConjectureLab.CollatzOccupancyComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A second term in the potential

Use the charge for the running minimum to pay the possible
loss in a mixed moment with a subcritical terminal exponent.
The resulting potential is decreasing and nonnegative.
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

def multiplier := (2:ℝ)^(above-below)
def discount := charge above critical / multiplier
def gain := (factor below - rate) / rate

theorem multiplier_ge : 1 ≤ multiplier :=
  one_le_rpow (by norm_num) (sub_nonneg.mpr (below_lt.trans above_gt).le)

theorem multiplier_pos : 0 < multiplier := zero_lt_one.trans_le multiplier_ge

theorem discount_pos : 0 < discount :=
  div_pos (charge_pos critical_pos.le above_gt rate_lt) multiplier_pos

theorem gain_pos : 0 < gain :=
  div_pos (sub_pos.mpr (factor_strict below_lt.ne)) rate_pos

theorem discount_eq : discount * multiplier = charge above critical :=
  div_mul_cancel₀ _ multiplier_pos.ne'

theorem fee_half : fee above critical ≤ 1/2 := by
  have a := critical_pos.trans above_gt
  have b := rpow_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) critical_pos.le
  have e : (above-critical)/above ≤ 1/2 := (div_le_iff₀ a).mpr (by linarith only [above_le])
  exact (mul_le_mul_of_nonneg_right b (div_nonneg (sub_nonneg.mpr above_gt.le) a.le)).trans
    (by simpa only [one_mul] using e)

theorem fee_discount : fee above critical + discount * multiplier ≤ 1 := by
  have p := rate_pos
  rw [discount_eq,charge,← show rate = factor critical from rfl]
  field_simp
  linarith only [fee_half,rate_gt]

def bank (k : ℕ) := reserve above critical k / rate^k

theorem bank_eq (k : ℕ) :
    bank k = moment above critical k - fee above critical * cost above rate k := by
  rw [bank,reserve,moment,joint,cost,mass,total,total,total,← mul_div_assoc,← sub_div,
    mul_sum,← sum_sub_distrib]
  rfl

theorem bank_step (k : ℕ) :
    charge above critical * cost above rate k ≤ bank k - bank (k+1) :=
  pay critical_pos.le above_gt k

theorem moment_step (k : ℕ) :
    gain * moment above below k ≤ moment above below (k+1) - moment above below k +
      (multiplier - 1)*cost above rate (k+1) := by
  have a := rate_pos
  rw [gain,moment,moment,cost,pow_succ,multiplier]
  field_simp
  linarith only [joint_step (below_lt.trans above_gt).le k]

end
end Occupancy
end ConjectureLab.Collatz

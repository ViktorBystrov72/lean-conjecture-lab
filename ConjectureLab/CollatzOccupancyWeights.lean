module

public import ConjectureLab.CollatzOccupancyLoss
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A polynomial weight below the square-root threshold

Summation by parts will use an exponent (1+theta)/4.
One quarter is reserved for the interval count and the
remaining theta/4 compensates the moving lower barrier.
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

def power := (1+critical)/4
def poly (a : ℝ) (k : ℕ) := ((k:ℝ)+1)^a
def remainder (k : ℕ) := profileConstant above / poly (3/2-power) k

theorem power_pos : 0 < power := by unfold power; linarith only [critical_pos]

theorem power_lt : power < 1/2 := by unfold power; linarith only [critical_lt]

theorem poly_pos (a : ℝ) (k : ℕ) : 0 < poly a k := by unfold poly; positivity

theorem poly_increment (k : ℕ) :
    poly power (k+1) ≤ poly power k + poly power k / (k+1:ℝ) := by
  let x := (k:ℝ)+1
  have p : 0 < x := by unfold x; positivity
  have e : (1:ℝ) ≤ (x+1)/x := by rw [le_div_iff₀ p]; linarith
  have a := rpow_le_rpow_of_exponent_le e (show power ≤ 1 by linarith only [power_lt])
  rw [div_rpow (by linarith) p.le,rpow_one,div_le_iff₀ (rpow_pos_of_pos p _)] at a
  rw [poly,poly,Nat.cast_add_one]
  change (x+1)^power ≤ x^power + x^power/x
  exact a.trans_eq (by field_simp)

theorem remainder_nonneg (k : ℕ) : 0 ≤ remainder k :=
  div_nonneg (profileConstant_pos above_gt).le (poly_pos _ _).le

theorem summable_remainder : Summable remainder := by
  have a : Summable fun k : ℕ => 1 / (k:ℝ)^(3/2-power) :=
    summable_one_div_nat_rpow.mpr (by linarith only [power_lt])
  have b := ((summable_nat_add_iff 1).mpr a).mul_left (profileConstant above)
  unfold remainder poly
  simpa only [Nat.cast_add_one,mul_one_div] using b

theorem correction_bound (k : ℕ) :
    poly power k / (k+1:ℝ) * credit (k+1) ≤ remainder k := by
  have p := poly_pos power k
  have a : √((k:ℝ)+1) ≤ √((↑(k+1):ℝ)+1) := sqrt_le_sqrt (by push_cast; linarith)
  have h := (credit_bound (k+1)).trans (div_le_div_of_nonneg_left
    (profileConstant_pos above_gt).le (by positivity) a)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ poly power k / (k+1:ℝ))).trans_eq ?_
  rw [remainder,poly,poly,sqrt_eq_rpow,rpow_sub (by positivity),
    show (3:ℝ)/2 = 1+1/2 by norm_num,rpow_add (by positivity),rpow_one]
  field_simp

end
end Occupancy
end ConjectureLab.Collatz

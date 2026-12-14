module

public import ConjectureLab.CollatzJointPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Subtracting the mass lost at each doubling of the period
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Joint

noncomputable section

open Finset Filter Partners Savings InverseMass Real ResidueBounds

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def loss (k x : ℕ) := fee k x - fee (k+1) x

theorem loss_nonneg (k x : ℕ) : 0 ≤ loss k x :=
  sub_nonneg.mpr (fee_anti x (Nat.le_succ k))

theorem loss_lift (k a z : ℕ) : loss k (2^(k+1+1)*z+a) = loss k a := by
  rw [loss,loss,fee_lift (k+1),pow_succ 2 (k+1),mul_assoc,fee_lift]

theorem loss_mean (k : ℕ) :
    ∑ a ∈ range (2^(k+1+1)), loss k a / (2:ℝ)^(k+1+1) =
      amount k - amount (k+1) := by
  have h : ∑ a ∈ range (2^(k+1+1)), fee k a =
      2 * ∑ a ∈ range (2^(k+1)), fee k a := by
    rw [pow_succ,mul_two,sum_range_add,two_mul]
    have e (a : ℕ) : fee k (2^(k+1)+a) = fee k a := by
      simpa only [mul_one] using fee_lift k a 1
    simp only [e]
  rw [← sum_div]
  unfold loss amount
  rw [sum_sub_distrib,h,sub_div,pow_succ (2:ℝ) (k+1),mul_comm (2:ℝ),
    mul_div_mul_right _ _ (by norm_num)]

theorem loss_sum (q k : ℕ) :
    ∑ x ∈ band q (k+1), due (loss k) x = cost (2*q) k - cost q (k+1) := by
  rw [cost,cost,← band_next,← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  unfold due loss
  split <;> simp only [sub_self,sub_div]

theorem cost_step (l : 0 < q) (p : 32768 ≤ 2^(k+1+1)) (w : c ≤ lower q) :
    cost q (k+1) ≤ cost (2*q) k - c*(amount k-amount (k+1)) := by
  rw [le_sub_comm,← loss_sum,integrate (loss_lift k),← loss_mean,mul_sum]
  apply sum_le_sum
  intro a h
  exact mul_le_mul_of_nonneg_right (w.trans (row_floor l p (mem_range.mp h)))
    (div_nonneg (loss_nonneg _ _) (by positivity))

theorem cost_bound (l : 0 < q) (p : 32768 ≤ 2^(k+1)) (w : upperRow q ≤ c) :
    cost q k ≤ c*amount k := by
  rw [cost,integrate (fee_lift k),amount,sum_div,mul_sum]
  apply sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_right ((row_roof l p a).trans w)
    (div_nonneg (fee_nonneg _ _) (by positivity))

end
end Joint
end ConjectureLab.Collatz

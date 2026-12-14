module

public import ConjectureLab.CollatzDescentIncrements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# First three moments of the depth

The cost of clipping a negative value can be paid by the
increase of the mean. No independence between two times of
the original Collatz trajectory is assumed.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

def depth (k : ℕ) := expect k id
def second (k : ℕ) := expect k (fun v => v^2)
def third (k : ℕ) := expect k (fun v => v^3)

theorem depth_zero : depth 0 = 0 := expect_zero _
theorem second_zero : second 0 = 0 := by simp [second,expect_zero]
theorem third_zero : third 0 = 0 := by simp [third,expect_zero]

theorem depth_step (k : ℕ) : depth (k+1) = depth k + expect k overshoot := by
  rw [depth,expect_step,funext update_linear,depth]
  exact expect_add id overshoot k

theorem depth_mono : Monotone depth := by
  apply monotone_nat_of_le_succ
  intro k
  rw [depth_step]
  exact le_add_of_nonneg_right ((expect_const k 0).symm.le.trans
    (expect_mono (fun v _ => overshoot_nonneg v) k))

theorem depth_nonneg (k : ℕ) : 0 ≤ depth k := depth_zero.symm.trans_le (depth_mono k.zero_le)

theorem depth_one : depth 1 = leftProb * rise := by
  rw [depth,show (1:ℕ) = 0+1 by rfl,expect_step,expect_zero,update,
    max_eq_left (sub_nonpos.mpr fall_pos.le)]
  simp

theorem second_step (k : ℕ) : second (k+1) ≤ second k + rise*fall := by
  rw [second,expect_step]
  refine (expect_mono (fun v _ => square_upper v) k).trans_eq ?_
  rw [expect_add,expect_const,second]

theorem second_loss (k : ℕ) :
    second k + rise*fall ≤ second (k+1) + fall * expect k overshoot := by
  have h := expect_mono (fun _ a => square_lower a) k
  rw [expect_add,expect_const,expect_add,expect_mul] at h
  rw [second,second,expect_step]
  exact h

theorem third_step (k : ℕ) :
    third (k+1) ≤ third k + 3*(rise*fall)*depth k + leftProb*rise^3 := by
  rw [third,expect_step]
  refine (expect_mono (fun _ a => cube_upper a) k).trans_eq ?_
  rw [expect_add,expect_const,expect_add,expect_mul]
  rfl

theorem second_bounds (k : ℕ) :
    second k ≤ k*(rise*fall) ∧ k*(rise*fall) ≤ second k + fall*depth k := by
  induction k with
  | zero => simp [second_zero,depth_zero]
  | succ k ih =>
    rw [Nat.cast_succ,depth_step]
    constructor
    · linarith only [ih.1,second_step k]
    linarith only [ih.2,second_loss k]

end
end Descent
end ConjectureLab.Collatz

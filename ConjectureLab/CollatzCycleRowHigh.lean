module

public import ConjectureLab.CollatzCycleRowWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A rational bound for cycles with a small log gap

For a log gap at most one the factor in the period estimate
is less than 32. Every positive cycle whose vertices are at
least 2^200 meets the gap condition.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CycleRows
open Finset

noncomputable section

open OddMass InverseMass Partners Periods Filter

variable {x y z n m i j t d k r b u p : ℕ}

theorem exp_bound : Real.exp 2 < 8 := by
  have a := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)
  have e : Real.exp 2 = Real.exp (1/16)^32 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [e]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le a 32).trans_lt (by norm_num)

theorem small_gap (h : Periods.Lap n p) (lo : ∀ x ∈ vertices n p, 2^200 ≤ x) :
    gap p (oddSteps p n) ≤ 1 :=
  h.bound.trans ((periodic_track.cost 200 h.sub lo).trans (by norm_num))

theorem row_nonneg (d : ℕ) : 0 ≤ row d := by
  rw [row_eq]
  exact tsum_nonneg (term_nonneg _)

theorem narrow_bound (h : Periods.Lap n p) (b : band p (oddSteps p n) d)
    (a : gap p (oddSteps p n) ≤ 1) : (p:ℝ) ≤ 32*d*row d := by
  have q := period_in_band h b a
  rw [show (1:ℝ)+1=2 by norm_num] at q
  apply q.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [exp_bound]) (by positivity)) (row_nonneg d)

theorem high_bound (h : Periods.Lap n p) (b : band p (oddSteps p n) d)
    (lo : ∀ x ∈ vertices n p, 2^200 ≤ x) : (p:ℝ) ≤ 32*d*row d :=
  narrow_bound h b (small_gap h lo)

theorem small_given_gap (h : Periods.Lap n p) (a : 1 < gap p (oddSteps p n)) :
    ∃ x ∈ vertices n p, x < 2^200 := by
  by_contra! l
  exact a.not_ge (small_gap h l)

def sample (p u : ℕ) := Nat.log 2 (depth p u)

theorem sampled (h : Periods.Lap n p) :
    band p (oddSteps p n) (2^sample p (oddSteps p n)) := by
  have lt := Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (depth p (oddSteps p n))
  rw [pow_succ'] at lt
  exact ⟨Nat.pow_log_le_self _ (depth_pos h).ne',lt.le⟩

end
end CycleRows
end ConjectureLab.Collatz

module

public import ConjectureLab.CollatzIncrementMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite variation both on average and at every fixed integral target
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass

theorem weight_le (l : 0 < d) (u : ¬3 ∣ z) : weight d z ≤ best z d := by
  obtain ⟨_,p⟩ := opt_at l u
  exact gain_le p.path

theorem diff_control (l : 0 < d) (u : ¬3 ∣ z) :
    -(3*best z d/16) ≤ diff d z ∧ diff d z ≤ best z (d+1)/3 := by
  obtain ⟨y,p⟩ := opt_at l u
  obtain ⟨a,b⟩ := diff_bounds l p
  rw [next_weight] at b
  refine ⟨?_,b.trans (div_le_div_of_nonneg_right (weight_le (Nat.succ_pos d) u) (by norm_num))⟩
  have v : -3 ≤ bonus y := by unfold bonus; split_ifs <;> norm_num
  have e := mul_le_mul_of_nonneg_left v (gain_pos (time d z) d).le
  linarith only [a,e,gain_le p.path]

theorem point_variation (u : ¬3 ∣ z) : Summable (fun d => |diff d z|) := by
  have s : Summable (fun d => best z (d+1)) := (summable_nat_add_iff 1).mpr (converges u)
  refine ((converges u).add s).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_gt_atTop 0] with d l
  rw [Real.norm_eq_abs,abs_abs]
  obtain ⟨a,b⟩ := diff_control l u
  exact abs_le.mpr ⟨by linarith only [a,best_pos z d,best_pos z (d+1)],
    by linarith only [b,best_pos z d,best_pos z (d+1)]⟩

theorem spread_sum : Summable spread := by
  refine (DyadicMin.summable.div_const 2).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_gt_atTop 0] with d l
  rw [Real.norm_eq_abs,abs_of_nonneg ((abs_nonneg _).trans (spread_bounds l).1)]
  exact spread_le l

def ceiling (z : ℕ) : ℝ := ∑' d, diff d z

theorem correction_limit (u : ¬3 ∣ z) :
    Tendsto (fun d => correction d z) atTop (nhds (ceiling z)) := by
  have h : Summable (fun d => diff d z) := by
    refine (point_variation u).of_norm_bounded_eventually_nat ?_
    exact Eventually.of_forall fun _ => (Real.norm_eq_abs _).le
  have e : correction 0 z = 0 := by simp [correction]
  simpa only [ceiling,diff,sum_range_sub (fun d => correction d z),e,sub_zero] using
    h.hasSum.tendsto_sum_nat

theorem average_limit : ∃ c, Tendsto average atTop (nhds c) := by
  have h : Summable (fun d => average (d+1) - average d) := by
    refine spread_sum.of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_gt_atTop 0] with d l
    rw [Real.norm_eq_abs]
    exact (spread_bounds l).1
  have e : average 0 = 0 := by simp [average,correction]
  refine ⟨∑' d, (average (d+1) - average d),?_⟩
  simpa only [sum_range_sub average,e,sub_zero] using h.hasSum.tendsto_sum_nat

end
end ConjectureLab.Collatz.Increments

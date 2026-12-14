module

public import ConjectureLab.CollatzCycleRowScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Lower bounds over an interval of odd depths

Each cycle forces a lower bound throughout the upper half of
its chosen depth range. In particular a single dyadic depth in
this range records a contribution proportional to the period.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CycleRows
open Finset

noncomputable section

open OddMass InverseMass Partners Periods Filter

variable {x y z n m i j t d k r b u p : ℕ}

def band (p u d : ℕ) : Prop := d ≤ depth p u ∧ depth p u ≤ 2*d

theorem band.pos (h : band p u d) (pu : 0 < u) (a : 0 < gap p u) : 0 < d := by
  have := depth_ge a
  have := h.2
  omega

theorem band.period (b : band p (oddSteps p n) d) (h : Periods.Lap n p) : p ≤ 4*d := by
  have := time_bound h
  have := depth_ge h.positive
  have := b.2
  omega

theorem power_bound (pd : 0 < d) : 2*d ≤ 2^d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl|pd
    · decide
    rw [pow_succ]
    have := ih pd
    omega

theorem band.product (a : 0 < gap p u) (b : band p u d) :
    (u:ℝ) ≤ 2*d*gap p u := by
  have le : (u:ℝ)*laps p u ≤ 2*d := by exact_mod_cast b.2
  have e := mul_le_mul_of_nonneg_left (lap_bounds a).1 (Nat.cast_nonneg u : (0:ℝ) ≤ u)
  rw [mul_one,← mul_assoc] at e
  exact e.trans (mul_le_mul_of_nonneg_right le a.le)

theorem band.net (h : Periods.Lap n p) (b : band p (oddSteps p n) d) :
    (p:ℝ) ≤ 4*d*(3*gap p (oddSteps p n) - p/(2:ℝ)^d) := by
  have le : (p:ℝ) ≤ 2*oddSteps p n := by exact_mod_cast time_bound h
  have pd := b.pos h.odd_pos h.positive
  have pw : 2*(d:ℝ) ≤ 2^d := by exact_mod_cast power_bound pd
  have z : 2*(d:ℝ)*(p/(2:ℝ)^d) ≤ p := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (p:ℝ)]
    exact mul_le_mul_of_nonneg_right pw (by positivity)
  linarith only [z,le,b.product h.positive]

theorem subtotal_in_band (h : Periods.Lap n p) (b : band p (oddSteps p n) d)
    {G : ℝ} (g : gap p (oddSteps p n) ≤ G) :
    (p:ℝ) ≤ 4*Real.exp (1+G)*d*subtotal n p d := by
  let u := oddSteps p n
  let w := (laps p u:ℝ) * gap p u
  have a := subtotal_laps h b.1
  rw [neg_mul,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at a
  have l : w ≤ 1+G := (lap_bounds h.positive).2.le.trans (by linarith only [g])
  have c : 0 ≤ subtotal n p d := sum_nonneg fun _ _ => weight_nonneg _ _
  have e := a.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr l) c)
  apply (band.net h b).trans
  exact (mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ 4*d)).trans_eq (by ring)

theorem period_in_band (h : Periods.Lap n p) (b : band p (oddSteps p n) d)
    {G : ℝ} (g : gap p (oddSteps p n) ≤ G) :
    (p:ℝ) ≤ 4*Real.exp (1+G)*d*row d :=
  (subtotal_in_band h b g).trans (mul_le_mul_of_nonneg_left
    (subtotal_le_row h (b.pos h.odd_pos h.positive)) (by positivity))

theorem common_bound (h : Periods.Lap n p) (b : band p (oddSteps p n) d) :
    (p:ℝ) ≤ 4*Real.exp 268*d*row d := by
  simpa only [show (1:ℝ)+267=268 by norm_num] using period_in_band h b (gap_cap h)

end
end CycleRows
end ConjectureLab.Collatz

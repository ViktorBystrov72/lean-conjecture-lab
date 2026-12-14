module

public import ConjectureLab.CollatzCurveWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The depth forced by a sharp logarithmic estimate

A gap at least p^(-1-δ) bounds the sampling depth by twice
p^(2+δ). At that depth a cycle gives a lower bound of order
d^(-1+1/(2+δ)) for the harmonic sum.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CurveBounds

noncomputable section

open Periods Filter CycleRows OddMass

variable {n p d j k : ℕ} {δ β : ℝ}

theorem depth_estimate (h : Periods.Lap n p) (hd : 0 ≤ δ)
    (l : 1 ≤ (p:ℝ)^(1+δ) * |gap p (oddSteps p n)|) :
    (depth p (oddSteps p n) : ℝ) ≤ 2*(p:ℝ)^(2+δ) := by
  have pp : (1:ℝ) ≤ p := by exact_mod_cast h.long
  have hp : (0:ℝ) < p := by linarith
  have g := h.positive
  rw [abs_of_pos g,← div_le_iff₀ g] at l
  have a : (laps p (oddSteps p n) : ℝ) < 1 / gap p (oddSteps p n) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have b := Real.one_le_rpow pp (by linarith : 0 ≤ 1+δ)
  have ub : (laps p (oddSteps p n) : ℝ) ≤ 2*(p:ℝ)^(1+δ) := by linarith only [a,l,b]
  have count : (oddSteps p n : ℝ) ≤ p := by exact_mod_cast oddSteps_le p n
  rw [depth,Nat.cast_mul]
  apply (mul_le_mul count ub (by positivity) hp.le).trans_eq
  rw [show (2:ℝ)+δ=1+δ+1 by ring,Real.rpow_add hp (1+δ) 1,Real.rpow_one]
  ring

theorem size_at_depth (h : Periods.Lap n p) (b : band p (oddSteps p n) d)
    (hd : 0 ≤ δ) (l : 1 ≤ (p:ℝ)^(1+δ) * |gap p (oddSteps p n)|) :
    (d:ℝ)^((2+δ)⁻¹) ≤ 2*(p:ℝ) := by
  apply (Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by linarith)).mpr
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  have le : (d:ℝ) ≤ depth p (oddSteps p n) := by exact_mod_cast b.1
  apply (le.trans (depth_estimate h hd l)).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ 2+δ by linarith)

def scaledRow (β : ℝ) (d : ℕ) := (d:ℝ)^β * row d

theorem lower_at_depth (h : Periods.Lap n p) (b : band p (oddSteps p n) d)
    (hd : 0 ≤ δ) (l : 1 ≤ (p:ℝ)^(1+δ) * |gap p (oddSteps p n)|)
    (rate : 1-(2+δ)⁻¹ ≤ β) : 1 ≤ 8*Real.exp 268 * scaledRow β d := by
  have one : (1:ℝ) ≤ d := by exact_mod_cast b.pos h.odd_pos h.positive
  have pd : (0:ℝ) < d := by linarith
  have x := (Real.rpow_le_rpow_of_exponent_le one
    (show 1-β ≤ (2+δ)⁻¹ by linarith)).trans (size_at_depth h b hd l)
  have y := x.trans (mul_le_mul_of_nonneg_left (common_bound h b) (by norm_num))
  rw [Real.rpow_sub pd,Real.rpow_one,div_le_iff₀ (by positivity)] at y
  apply le_of_mul_le_mul_left _ pd
  rw [mul_one,scaledRow]
  exact y.trans_eq (by ring)

theorem large_period {m : ℕ} (h : Periods.Lap n p) (b : band p (oddSteps p n) d)
    (l : 16*m^16 ≤ d) : m ≤ p := by
  by_contra! bad
  have a := l.trans (b.1.trans (depth_le h))
  exact (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left bad (by decide : 16 ≠ 0)) (by decide : 0 < 16)).not_ge a

end
end CurveBounds
end ConjectureLab.Collatz

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Scalar identities in the triangular-prism slab estimate. -/
namespace OrourkeSofa.Reflex

theorem narrow_uniform (w b : ℝ) (h : w^2 + 2*b^2 = 2) :
    12*((w-1)^2+b^2/3) - w^2 = (3*w-4)^2 := by
  nlinarith only [h]

theorem wide_uniform (s : ℝ) (hs : 0 ≤ s) :
    (Real.sqrt 2*s + Real.sqrt (1+s^2))^2 ≤ (1+s)^3 := by
  have h₂ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have h₁ := Real.sq_sqrt (show 0 ≤ 1+s^2 by positivity)
  have hsquare : (2*Real.sqrt 2*Real.sqrt (1+s^2))^2 = 8*(1+s^2) := by
    rw [mul_pow, mul_pow, h₂, h₁]
    ring
  have hbound : 2*Real.sqrt 2*Real.sqrt (1+s^2) ≤ 3+s^2 := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h)
      (show 0 < 2*Real.sqrt 2*Real.sqrt (1+s^2)+(3+s^2) by positivity)
    nlinarith only [hsquare, sq_nonneg (1-s^2), hp]
  have h := mul_nonneg hs (sub_nonneg.mpr hbound)
  calc
    _ = (Real.sqrt 2)^2*s^2 + (2*Real.sqrt 2*Real.sqrt (1+s^2))*s +
          (Real.sqrt (1+s^2))^2 := by ring
    _ ≤ (1+s)^3 := by rw [h₂,h₁]; nlinarith only [h]

theorem chord_depth_comparison :
    (11/6 : ℚ)*(1+1/70)^2 < 1037178769323/549755813888 := by norm_num

#print axioms narrow_uniform
#print axioms wide_uniform
#print axioms chord_depth_comparison
end OrourkeSofa.Reflex

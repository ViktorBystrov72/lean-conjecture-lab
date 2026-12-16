import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Exact scalar checks for the local isolation of the extremal critical pose. -/

namespace OrourkeSofa.Isolation

/-- Both witness boxes stay in the diagonal strip, including all boundary faces. -/
theorem boxes_in_strip (x y : ℝ)
    (h : (-11/8 ≤ x ∧ x ≤ -9/8 ∧ 0 ≤ y ∧ y ≤ 1) ∨
         (0 ≤ x ∧ x ≤ 1 ∧ 17/8 ≤ y ∧ y ≤ 19/8)) :
    0 ≤ y - 1 - x ∧ y - 1 - x ≤ Real.sqrt 2 := by
  have hmax : (11/8 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  rcases h with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> constructor <;> linarith

/-- Even an arbitrarily small nonzero tilt forces the full-width block outside
the slab. Here c is the positive diagonal entry of a unit rotation row and d
is the norm of the two off-diagonal entries. -/
theorem row_width_gt_one (c d : ℝ) (hc : 0 ≤ c) (hunit : c^2 + d^2 = 1)
    (hd : 0 < d) (hd' : d < 1/4) : 1 < c + d/4 := by
  have h : 1 - c ≤ d^2 := by
    by_cases hc' : c ≤ 1
    · nlinarith [mul_nonneg hc (sub_nonneg.mpr hc')]
    · nlinarith [sq_nonneg d]
  nlinarith [mul_pos hd (sub_pos.mpr hd')]

/-- The inequality at the shell of radius 1/32, allowing a coordinate
error at each end of the measured width. -/
theorem shell_row_bound (c d t : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hunit : c^2 + d^2 = 1) (hd' : d ≤ 1/32) (hw : c + d/4 ≤ 1 + 4*t) :
    d ≤ 32*t := by
  have hc' : c ≤ 1 := by nlinarith [sq_nonneg d]
  have h : 1 - c ≤ d^2 := by nlinarith [mul_nonneg hc (sub_nonneg.mpr hc')]
  nlinarith [mul_nonneg hd (sub_nonneg.mpr hd')]

/-- Exact scales used in the strip, its offset, volume and rigid-pose estimates.
The first entry bounds √2 by 2 when estimating the excess strip width. -/
theorem quantitative_scales :
    let e : ℝ := 10^(-18 : ℤ)
    let tau : ℝ := 10^(-6 : ℤ)
    let r : ℝ := 1/64
    let t : ℝ := 10^(-5 : ℤ)
    (10^(-9 : ℤ) : ℝ)^2 = e ∧
    2*21*20*(10^(-9 : ℤ) : ℝ) < tau ∧
    2*tau+e < 3*tau ∧ 3*tau < r^2/4 ∧
    1/200 < (7/5 : ℝ)-r-e/2-11/8 ∧
    24*21*(10^(-9 : ℤ) : ℝ) < tau ∧
    4*tau < t/2 ∧ e < t^3/2 ∧ 2100*t < 1/32 := by
  norm_num

#print axioms shell_row_bound
#print axioms quantitative_scales
#print axioms boxes_in_strip
#print axioms row_width_gt_one

end OrourkeSofa.Isolation

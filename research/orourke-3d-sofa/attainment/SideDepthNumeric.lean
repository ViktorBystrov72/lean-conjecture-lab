import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Certificates for the tube-end relaxation

These are the scalar steps behind SIDE_DEPTH_NUMERIC.md.
The geometry of the relaxation and of the diagonal cross-section is a written
argument; the algebra below is machine checked. The relaxation is the one
of TUBE_END.md: a body in a tube of unit square section, the origin on the
end face, with orthonormal forms f, g, h and the conditions f, g <= 1,
-beta <= h <= 1-beta and f >= 0 or g >= 0.
-/

namespace OrourkeSofa.SideDepthNumeric

/-- Two sided rational bounds for the square root of two. -/
theorem sqrt2_bounds : (1414213/1000000 : Real) < Real.sqrt 2 ∧
    Real.sqrt 2 < (1414214/1000000 : Real) := by
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num : (0:Real) ≤ 2)
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have h1 : ((1414213 : Real)/1000000)^2 < 2 := by norm_num
  have h2 : 2 < ((1414214 : Real)/1000000)^2 := by norm_num
  have h3 : 0 ≤ (1414213 : Real)/1000000 := by norm_num
  have h4 : 0 ≤ (1414214 : Real)/1000000 := by norm_num
  constructor <;> nlinarith

/-- The diagonal frame has two rows of axial coefficient 1/sqrt 2. -/
theorem frame_orthonormal : (1/Real.sqrt 2)^2 + (1/Real.sqrt 2)^2 = 1 ∧
    (1/Real.sqrt 2)*(-1/Real.sqrt 2) + (1/Real.sqrt 2)*(1/Real.sqrt 2) = 0 := by
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num : (0:Real) ≤ 2)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  have hpow : (1/Real.sqrt 2)^2 = 1/((Real.sqrt 2)^2) := by rw [div_pow]; norm_num
  constructor
  · rw [hpow, hs]; norm_num
  · have hp : (1/Real.sqrt 2)*(-1/Real.sqrt 2) = -((1/Real.sqrt 2)^2) := by ring
    rw [hp, show (1/Real.sqrt 2)*(1/Real.sqrt 2) = (1/Real.sqrt 2)^2 by ring, hpow, hs]
    ring

/-- The diagonal cross-section is the pentagon 0 <= y <= sqrt 2 - |x| on
|x| <= 1/2. On either half the upper boundary is affine. -/
theorem pentagon_area : (Real.sqrt 2 + (Real.sqrt 2 - 1/2)) / 2 = Real.sqrt 2 - 1/4 := by
  ring

/-- Both walls of the relaxation are touched by the diagonal body. -/
theorem wall_tangent : (1/2 + (Real.sqrt 2 - 1/2)) / Real.sqrt 2 = 1 ∧
    ((-(-1/2) : Real) + (Real.sqrt 2 - 1/2)) / Real.sqrt 2 = 1 := by
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num : (0:Real) ≤ 2)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  constructor
  · rw [show (1/2 + (Real.sqrt 2 - 1/2)) = Real.sqrt 2 by ring, div_self hne]
  · rw [show ((-(-1/2) : Real) + (Real.sqrt 2 - 1/2)) = Real.sqrt 2 by ring, div_self hne]

/-- The diagonal volume of the relaxation is below the two analytic constants
of the tube-end theorem and far below the volume of a relaxed maximizer. -/
theorem below_old_bounds : Real.sqrt 2 - 1/4 < Real.sqrt 3 ∧
    Real.sqrt 2 - 1/4 < (77/40 : Real) := by
  have h2 := Real.sq_sqrt (by norm_num : (0:Real) ≤ 2)
  have h3 := Real.sq_sqrt (by norm_num : (0:Real) ≤ 3)
  have p2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have p3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  constructor <;> nlinarith

/-- The side-depth margin: the axial distance 2/5 used by the side-depth
theorem lies strictly below one, and the rounded value of the second example stays below the
volume of a relaxed maximizer. -/
theorem side_depth_margin : (2/5 : Real) < 1 ∧ (1/5 : Real) < 1 ∧
    (1081945/1000000 : Real) < (77/40 : Real) := by
  norm_num

#print axioms sqrt2_bounds
#print axioms frame_orthonormal
#print axioms pentagon_area
#print axioms wall_tangent
#print axioms below_old_bounds
#print axioms side_depth_margin

end OrourkeSofa.SideDepthNumeric

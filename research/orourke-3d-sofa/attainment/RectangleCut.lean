import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Comparing supports on the boundary of a square of slopes

Coordinates are rescaled by r on the slope plane and by r^2 in
height. See RECTANGLE_CUT.md for the geometric use of the estimates.
-/

namespace OrourkeSofa.RectangleCut

/-- Loss on a vertical side localizes the first coordinate.
Use the test in the direction of the sign of X-x. -/
theorem horizontal (x y X Y z h : ℝ) (pos : 0 < h)
    (loss : x^2/2 - 3*h^2 ≤ z + x*X + y*Y)
    (plus : z + (x+h)*X + y*Y ≤ (x+h)^2/2 + h^2)
    (minus : z + (x-h)*X + y*Y ≤ (x-h)^2/2 + h^2) :
    |X-x| ≤ 5*h := by
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ pos
    nlinarith only [minus, loss, sq_nonneg h]
  · apply le_of_mul_le_mul_left _ pos
    nlinarith only [plus, loss, sq_nonneg h]

/-- The transverse coordinate has the smaller scale h^2. -/
theorem transverse (x y X Y z h : ℝ)
    (loss : x^2/2 - 3*h^2 ≤ z + x*X + y*Y)
    (plus : z + x*X + (y+1)*Y ≤ x^2/2 + h^2)
    (minus : z + x*X + (y-1)*Y ≤ x^2/2 + h^2) :
    |Y| ≤ 4*h^2 := by
  rw [abs_le]
  constructor <;> linarith only [loss, plus, minus]

/-- A vertical side has a uniform gap at a sample in the inner square. -/
theorem far (x y X Y z h : ℝ)
    (small : h^2 ≤ 1/1000) (side : x^2 = 1)
    (hx : x*X ≤ 1/3) (hy : y*Y ≤ 4*h^2) (top : z ≤ h^2) :
    z + x*X + y*Y + 1/10 ≤ x^2/2 - 3*h^2 := by
  linarith only [side, small, hx, hy, top]

/-- At fixed X compare the top heights z, z' for Y ≤ Y'.
The second point has an inner slope and respects the plane at y=1. -/
theorem fiber (z z' Y Y' y' s : ℝ) (ord : Y ≤ Y')
    (inner : y' ≤ 1/4) (support : z + y'*Y ≤ z' + y'*Y')
    (boundary : z' + Y' ≤ s) :
    3/4 * (Y'-Y) ≤ s - (z + Y) := by
  linarith only [support, boundary, mul_nonneg (sub_nonneg.mpr inner) (sub_nonneg.mpr ord)]

/-- A positive boundary gap persists or increases along the ray. -/
theorem keep (a b c d t : ℝ) (weight : 0 < a) (one : a ≤ 1)
    (touch : b = 0) (gap : 0 ≤ t) (enough : t ≤ c)
    (convex : c ≤ (1-a)*b+a*d) : t ≤ d := by
  subst b
  by_contra! bad
  have h : a*d < a*t := mul_lt_mul_of_pos_left bad weight
  linarith only [h, enough, convex, mul_nonneg (sub_nonneg.mpr one) gap]

#print axioms horizontal
#print axioms transverse
#print axioms far
#print axioms fiber
#print axioms keep

end OrourkeSofa.RectangleCut

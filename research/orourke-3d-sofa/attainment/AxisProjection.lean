import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Scalar tests for AXIS_PROJECTION.md, including the case when the
minimizer on the old end is also on the inner face.
-/

namespace OrourkeSofa.AxisProjection

theorem tilt (u x c k : ℝ) (hu : 0 < u)
    (compare : c*u ≤ x^2+u^2) (small : u ≤ c/2)
    (sector : 0 ≤ x) (upper : x ≤ k*u) : c ≤ 2*k^2*u := by
  apply le_of_mul_le_mul_right _ hu
  linarith only [compare, mul_self_le_mul_self sector upper, mul_le_mul_of_nonneg_right small hu.le]

theorem heightMin (s X Y M : ℝ) (hs : 0 < s) (hY : 0 ≤ Y)
    (minimizer : Y-s*X ≤ -s*M) : M ≤ X := by
  apply le_of_mul_le_mul_left _ hs
  linarith only [hY,minimizer]

theorem transverse (u x t p d h D A B : ℝ) :
    (p+x*d+t*h-A) - (p+(x-D*u)*d-B) =
       u*(D*d+h)+(t-u)*h-(A-B) := by ring

theorem tiltedHeight (u x t b d h y D A B : ℝ) :
    (y+(-x-t*b)*d+b*h-A) - (y-(x-D*u)*d-B) =
      (-D*u-t*b)*d+b*h+(B-A) := by ring

theorem innerBase (s X W d R : ℝ) (unit : W ≤ 1) (norm : 1 ≤ R)
    (bad : R < W-X+s*d) : X < s*d := by linarith only [unit,norm,bad]

theorem radialMargin (a x t b : ℝ) (pos : 0 ≤ a) (ratio : 4*x ≤ a)
    (first : 2*x*t*b+t^2*b^2 ≤ a^2/32) (second : b^2 ≤ a^2/16) :
    a*|x-a|/4 ≤ (x-a)^2-(-x-t*b)^2-b^2 := by
  rw [abs_of_nonpos (show x-a ≤ 0 by linarith)]
  linarith only [first,second,mul_le_mul_of_nonneg_left ratio pos,sq_nonneg a]

theorem sqrtMargin (a s r l : ℝ) (hr : r ≤ 2) (hl : l ≤ 2)
    (nonneg : 0 ≤ a) (sl : 0 < r+l)
    (gap : a*|s|/4 ≤ r^2-l^2) : a*|s|/16 ≤ r-l := by
  apply le_of_mul_le_mul_right _ sl
  have pp : 0 ≤ a*|s| := mul_nonneg nonneg (abs_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hr hl) pp,gap]

theorem exactSign (a s x z c g : ℝ) (ha : 0 < a) (hs : 0 < |s|)
    (hx : 0 ≤ x) (small : x ≤ |s|/64) (tilt : z ≤ 2*a)
    (side : 0 ≤ c) (radial : a*|s|/16 ≤ g) : 0 < -z*x+c+g := by
  linarith only [radial,side,mul_le_mul_of_nonneg_right tilt hx,
    mul_le_mul_of_nonneg_left small ha.le,mul_pos ha hs]

#print axioms tilt
#print axioms heightMin
#print axioms transverse
#print axioms tiltedHeight
#print axioms innerBase
#print axioms radialMargin
#print axioms sqrtMargin
#print axioms exactSign

end OrourkeSofa.AxisProjection

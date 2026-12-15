import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Estimates for exposed faces at the end of a horizontal contact arc

The geometric use of these inequalities is in CONE_ENDPOINT.md.
-/

namespace OrourkeSofa.ConeEndpoint

/-- A nonnegative affine density with endpoint values A and B on
[0,1] puts at least d² times its full mass on a subinterval of length d. -/
theorem affine_mass (A B l d : ℝ) (a : 0 ≤ A) (b : 0 ≤ B)
    (left : 0 ≤ l) (length : 0 ≤ d) (right : l+d ≤ 1) :
    d^2*(A+B) ≤ d*((2-2*l-d)*A+(2*l+d)*B) := by
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr right) a) length,
    mul_nonneg (mul_nonneg left b) length]

/-- A fixed fraction of the first face stays away from zero. Both
faces have the same small lower bound in the chosen coordinate. -/
theorem no_mass (A B c d e : ℝ) (mean : A+B ≤ e)
    (lower : -e ≤ B) (fraction : c*d-e ≤ A) (small : 3*e < c*d) : False := by
  linarith

/-- A lower strip of Y-sections inherits part of the circular height. -/
theorem section_bound (h w l F : ℝ) (radius : w^2=1+h^2) (upper : w ≤ 2)
    (positive : 0 ≤ w-1) (fraction : l ≤ 1/2)
    (interpolate : (1-l)*w+l ≤ F) : 1+h^2/6 ≤ F := by
  linarith only [radius, interpolate, mul_nonneg positive (sub_nonneg.mpr upper),
    mul_nonneg positive (sub_nonneg.mpr fraction)]

/-- A material coordinate strictly inside the interval of maximizers
between 0 and -h realizes a strictly positive support tilt in magnitude. -/
theorem sweep (h v F : ℝ) (pos : 0 < h) (small : v < h/6)
    (section_bound : 1+h^2/6 ≤ F) : 1 < F-h*v := by
  linarith only [section_bound, mul_pos pos (sub_pos.mpr small)]

/-- An upper sample at a slope (-h,t) is confined in absolute
horizontal coordinate by the supports at 0 and -2h. -/
theorem confined (h x z ty C K : ℝ) (pos : 0 < h)
    (left : z-2*h*x ≤ 0) (right : z ≤ 0) (high : 0 ≤ C)
    (sample : z-h*x+ty=C) (tilt : ty ≤ K*h^2) :
    -K*h ≤ x ∧ x ≤ K*h := by
  constructor
  · apply le_of_mul_le_mul_left _ pos
    linarith
  · apply le_of_mul_le_mul_left _ pos
    linarith

/-- On a vertex section containing a point at horizontal coordinate
zero the two bracketing slope tests force every maximizing X to be zero. -/
theorem empty_section (h x z : ℝ) (pos : 0 < h)
    (left : z-2*h*x ≤ 0) (right : z ≤ 0) (sample : 0 ≤ z-h*x) : x = 0 := by
  have hx : h*x=0 := by linarith
  exact (mul_eq_zero.mp hx).resolve_left pos.ne'

/-- A reflected segment forces every contact on the positive side
of the horizontal slope interval to lie at or beyond its endpoint. -/
theorem beyond (s x y z t D L : ℝ) (pos : 0 < s)
    (support : z+t*y ≤ 1) (sample : z+s*x+t*y = D)
    (line : 1+s*L ≤ D) : L ≤ x := by
  apply le_of_mul_le_mul_left _ pos
  linarith

/-- The opposite left secant, from an upper error at the left endpoint
and a lower bound at the sample. The step is h = |s| sqrt t. -/
theorem left_secant (F G F₀ G₀ x v h K : ℝ) (hp : 0 < h)
    (contact : F-h*x ≤ G) (low : F₀ ≤ F)
    (high : G ≤ G₀+K*h^2) (smooth : G₀ ≤ F₀-h*v+h^2/2) :
    v-(K+1/2)*h ≤ x := by
  apply le_of_mul_le_mul_left _ hp
  linarith

/-- Either endpoint value of a nonnegative affine coordinate is at
most three times its mean under a nonnegative affine density. -/
theorem affine_mean (A B u v m : ℝ) (a : 0 ≤ A) (b : 0 ≤ B)
    (positive : 0 < A+B) (left : 0 ≤ u) (right : 0 ≤ v)
    (mean : 3*(A+B)*m=(2*A+B)*u+(A+2*B)*v) :
    u ≤ 3*m ∧ v ≤ 3*m := by
  constructor
  · apply le_of_mul_le_mul_left _ positive
    linarith only [mean, mul_nonneg a left, mul_nonneg a right, mul_nonneg b right]
  · apply le_of_mul_le_mul_left _ positive
    linarith only [mean, mul_nonneg b right, mul_nonneg a left, mul_nonneg b left]

/-- The sector samples cannot meet the upper bound from the mean. -/
theorem sector (x y t k e : ℝ) (tp : 0 < t) (kp : 0 < k)
    (ratio : k*y ≤ x) (height : t^2/4 ≤ t*y)
    (bound : x ≤ 3*e*t) (small : 12*e < k) : False := by
  have lower : t/4 ≤ y := by
    apply le_of_mul_le_mul_left _ tp
    linarith
  linarith only [ratio, bound, mul_le_mul_of_nonneg_left lower kp.le,
    mul_lt_mul_of_pos_right small tp]

#print axioms affine_mass
#print axioms no_mass
#print axioms section_bound
#print axioms sweep
#print axioms confined
#print axioms empty_section
#print axioms beyond
#print axioms left_secant
#print axioms affine_mean
#print axioms sector

end OrourkeSofa.ConeEndpoint

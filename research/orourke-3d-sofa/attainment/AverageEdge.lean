import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Scalar estimates for the section and edge argument

In AVERAGED_CUT.md the comparison on a fixed material section
uses an affine function of t against its convex maximum.
-/

namespace OrourkeSofa.AverageEdge

theorem localize (x X b e : ℝ) (minimizer : b ≤ -X^2/2+e)
    (lower : x^2/2-x*X-e ≤ b) : (x-X)^2 ≤ 4*e := by
  linarith only [minimizer, lower]

theorem far (z Y A B t R u e : ℝ) (dist : R/2 ≤ R-t)
    (sign : u ≤ Y) (start : A-(z+t*Y) ≤ e)
    (endpoint : z+R*Y ≤ B) (secant : B-A ≤ (R-t)*u) :
    R*(Y-u) ≤ 2*e := by
  linarith only [mul_le_mul_of_nonneg_right dist (sub_nonneg.mpr sign),
      start, endpoint, secant]

theorem alongSection (a b s y z t l : ℝ) (upper : b-a ≤ (t-s)*(y+l))
    (contact : a=z+s*y) : b-(z+t*y) ≤ (t-s)*l := by
  linarith only [upper, contact]

theorem lip (a b x X X' p : ℝ)
    (atX : b ≤ a-p*(X'-X)) :
    (b+x*X')-(a+x*X) ≤ (x-p)*(X'-X) := by
  linarith only [atX]

theorem window (m c b g k d : ℝ)
    (gap : m=c+g) (localBound : m-b ≤ k*d)
    (radius : 2*k*d ≤ g) : c+g/2 ≤ b := by
  linarith only [gap, localBound, radius]

theorem cube (g d J : ℝ) (hd : 0 < d)
    (energy : (g/2)^2 * (g/d) ≤ J) :
    g^3 ≤ 4*d*J := by
  field_simp at energy
  linarith only [energy]

theorem powerBalance (a u v R : ℝ) (ha : 0 < a) (hR : 0 < R)
    (hu : 0 ≤ u)
    (first : u^4=R^6*v^5) (scaling : R^10*v^5=a^4) :
    R*u=a := by
  have h : (R*u)^4=a^4 := by rw [mul_pow, first, ← scaling]; ring
  have k := mul_nonneg hR.le hu
  have t : (R*u)^2=a^2 := by
    apply mul_left_cancel₀ (show ((R*u)^2+a^2) ≠ 0 by positivity)
    linarith only [h]
  apply mul_left_cancel₀ (show R*u+a ≠ 0 by positivity)
  linarith only [t]

#print axioms localize
#print axioms far
#print axioms alongSection
#print axioms lip
#print axioms window
#print axioms cube
#print axioms powerBalance

end OrourkeSofa.AverageEdge

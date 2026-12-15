import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Three comparisons of a support plane

Auxiliary estimates for PRESSURE_STRIPS.md. The averaged excess at
a probe controls a pressure ratio. Two successive scales then
supply an invertible pair of differences between three probes.
-/

namespace OrourkeSofa.PressureStrips

/-- The Taylor error in a height comparison with one controlled
first derivative. Here D is the maximum size of the change, and
b bounds its negative part. -/
theorem height (ρ D b L k slope change error : ℝ)
    (hb : 0 ≤ b) (hk : 0 ≤ k) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (lower : -b ≤ change) (upper : change ≤ D)
    (s₁ : -k ≤ slope) (s₂ : slope ≤ L)
    (cost : L*b + k*D + |error| < ρ) :
    1 < 1 + ρ + slope*change + error := by
  rcases le_total 0 change with pos | neg
  · linarith only [cost, neg_abs_le error, mul_nonneg hL hb,
      mul_le_mul_of_nonneg_left upper hk, mul_le_mul_of_nonneg_right s₁ pos]
  · linarith only [cost, neg_abs_le error, mul_nonneg hk hD,
      mul_le_mul_of_nonneg_left lower hL, mul_le_mul_of_nonpos_right s₂ neg]

/-- A probe with small change in tilt bounds the pressure ratio.
The terms with constants b and d include the vertical rate and
the possible exceptional fraction. -/
theorem probe (a b d K h η w e gap : ℝ)
    (wh : 0 ≤ w) (hh : 0 < h) (bh : 0 ≤ b)
    (small : b*η+d ≤ a/2) (tilt : |e| ≤ η*h)
    (ng : 0 ≤ gap)
    (upper : gap ≤ -a*w*h+b*w*|e|+d*w*h+K*h^2) :
    a*w ≤ 2*K*h := by
  apply le_of_mul_le_mul_right _ hh
  linarith only [upper, ng, mul_le_mul_of_nonneg_left tilt (mul_nonneg bh wh),
    mul_le_mul_of_nonneg_right small (mul_nonneg wh hh.le)]

/-- The first scale that fails the tilt bound. -/
theorem triangle (h η ξ x y z : ℝ)
    (hh : 0 < h) (hx : |x| ≤ h) (hy : η*h < |y|)
    (hz : |z| ≤ 2*ξ*h) :
    2*(η-ξ)*h^2 < |x*z - y*(-2*h)| := by
  have p : |x*z| ≤ h*(2*ξ*h) := by
    rw [abs_mul]
    exact mul_le_mul hx hz (abs_nonneg _) hh.le
  have q := abs_sub_abs_le_abs_sub (y*(-2*h)) (x*z)
  rw [abs_sub_comm (y*(-2*h)), abs_mul y, show -2*h = -(2*h) by ring,
      abs_neg, abs_of_pos (by positivity : 0 < 2*h)] at q
  rw [show -2*h = -(2*h) by ring]
  linarith only [q, p, mul_lt_mul_of_pos_right hy hh]

/-- The gap between two successive tilt bounds is essential even
if the horizontal coordinate of the witness equals the full radius. -/
theorem thresholds (η r : ℝ) :
    2*(η*(1-r/2) - η*(1-r)) = η*r := by ring

/-- Subtract two of the nonnegative affine support gaps. -/
theorem strip (p q a b X Y u v l k K : ℝ)
    (g₁ : 0 ≤ p-u-(a-l)*X-(b-k)*Y)
    (g₂ : p-u-(a-l)*X-(b-k)*Y ≤ K)
    (h₁ : 0 ≤ q-u-(v-l)*X-(-k)*Y)
    (h₂ : q-u-(v-l)*X-(-k)*Y ≤ K) :
    |(a-v)*X+b*Y-(p-q)| ≤ K := by
  rw [abs_le]
  constructor <;> linarith only [g₁, g₂, h₁, h₂]

/-- Linear coordinates used in the two strips. -/
theorem inverse (x y z h X Y : ℝ) :
    let p := x*X+y*Y
    let q := (-2*h)*X+z*Y
    let det := x*z-y*(-2*h)
    z*p-y*q = det*X ∧ 2*h*p+x*q = det*Y := by
  dsimp
  constructor <;> ring

/-- Scale dependence in the sum over horizontal intervals. -/
theorem scale (R r s : ℝ) (inv : s*r=1) :
    s*(r*R)^2 = r*R^2 := by
  calc
    _ = (s*r)*(r*R^2) := by ring
    _ = _ := by rw [inv, one_mul]

#print axioms height
#print axioms probe
#print axioms triangle
#print axioms thresholds
#print axioms strip
#print axioms inverse
#print axioms scale

end OrourkeSofa.PressureStrips

import SwitchTorque
import Mathlib.Tactic.Ring

/-!
# Bounds without a first margin in FLAT_MODULUS.md

The projection estimates are used for the whole family of contacts.
The statements below have no division by a branch weight.
-/

namespace OrourkeSofa.FlatModulus

/-- Transfer the lower bound for the support at x to a test at u. -/
theorem witness (x u q f c : ℝ) (hx : 0 < x) (hu : x ≤ u)
    (hf : 0 ≤ f) (test : c*x^2 ≤ x*q-f) : c*u*x ≤ u*q-f := by
  have hq : c*x ≤ q := by
    apply le_of_mul_le_mul_right _ hx
    linarith only [hf, test]
  linarith only [test, mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hu)]

/-- Terms involving the probe height are absorbed before finding the last
curvature point. Variables are divided by the square of the target slope. -/
theorem curvature (c z A d n L : ℝ)
    (outer : c*z ≤ A+d*n) (opp : d*n ≤ 2*d*L+z*c/2) :
    c*z ≤ 2*A+4*d*L := by
  linarith only [outer, opp]

/-- Two probes of the small inner support. -/
theorem inner (x q t r : ℝ) (face : -r ≤ -x-t*q)
    (other : -x+2*t*|q| ≤ r) (ht : 0 ≤ t) : t*|q| ≤ 2*r ∧ x ≤ 3*r := by
  have hq := mul_le_mul_of_nonneg_left (neg_abs_le q) ht
  constructor <;> linarith only [face, other, hq]

/-- A supporting affine form with a small vertical error has a controlled
slope error by testing on both sides. -/
theorem derivative (q w h E : ℝ) (hp : h*(q-w) ≤ E*h^2)
    (hm : h*(w-q) ≤ E*h^2) (hh : 0 < h) : |q-w| ≤ E*h := by
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ hh
    linarith only [hm]
  · apply le_of_mul_le_mul_left _ hh
    linarith only [hp]

/-- Cancellation in the first moment when the centered width is nearly tight. -/
theorem first (q q' k t d x : ℝ) :
    q-q'+(k*(d-k*t)-t)*x =
      (q-(1+k^2)*t)-q'+(1+k^2)*t*(1-x)+k*d*x := by ring

theorem support (G R p A Z : ℝ) (base : G ≤ R+p*Z)
    (area : A*Z ≤ G) (small : 2*p*Z ≤ A*Z+R) : G ≤ 3*R := by
  linarith only [base, area, small]

/-- The rectangle charge and the tail estimate give a bound on the full
mass. The letter r is the square root of the first modulus. -/
theorem integrate (G Z r H c : ℝ) (hr : 0 < r) (hc : 0 ≤ c)
    (small : 2*c ≤ 1) (project : r*Z ≤ r*H+G)
    (cost : G ≤ c*(r*Z)+r*H) (hh : 0 ≤ H) :
    G ≤ 3*r*H ∧ Z ≤ 4*H := by
  have h := mul_le_mul_of_nonneg_left project hc
  have hc' := mul_le_mul_of_nonneg_right small (mul_nonneg hr.le hh)
  by_cases hg : 0 ≤ G
  · have h' := mul_le_mul_of_nonneg_right small hg
    constructor
    · linarith only [cost, h, h', hc']
    · apply le_of_mul_le_mul_left _ hr
      linarith only [project, cost, h, h', hc']
  · constructor
    · linarith only [hg, mul_nonneg hr.le hh]
    · apply le_of_mul_le_mul_left _ hr
      linarith only [project, hg, mul_nonneg hr.le hh]

/-- Rational identities for the three exponent updates. -/
theorem steps (x y z w : ℝ) (h : y*(2+x) = x) (h' : 2*z = 1+y)
    (h'' : w*(1+z) = z) : z*(2+x) = 1+x ∧ w*(3+2*x) = 1+x := by
  have hz : z*(2+x) = 1+x := by
    linarith only [h, congrArg (fun r => r*(2+x)) h']
  refine ⟨hz, ?_⟩
  linarith only [hz, congrArg (fun r => w*r) hz, congrArg (fun r => r*(2+x)) h'']

/-- At the limiting exponent a = (s-1)/2 with s the positive square root
of three, the exponents for the second modulus and first height are b and z. -/
theorem fixed (s a b z : ℝ) (hs : s^2 = 3) (ha : 2*a = s-1)
    (hb : b*s = 2-s) (hz : z*s = 1) :
    a*(3+2*a) = 1+a ∧ b*(2+a) = a ∧ z*(2+a) = 1+a := by
  rw [show a = (s-1)/2 by linarith only [ha]]
  refine ⟨by linarith only [hs], ?_, ?_⟩
  · linarith only [hb, hs, congrArg (fun r => s*r) hb, congrArg (fun r => b*r) hs]
  · linarith only [hz, congrArg (fun r => s*r) hz, congrArg (fun r => z*r) hs]

#print axioms witness
#print axioms curvature
#print axioms inner
#print axioms derivative
#print axioms first
#print axioms support
#print axioms integrate
#print axioms steps
#print axioms fixed

end OrourkeSofa.FlatModulus

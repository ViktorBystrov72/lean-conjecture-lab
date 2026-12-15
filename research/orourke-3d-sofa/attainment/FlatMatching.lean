import SwitchTorque
import Mathlib.Tactic.Ring

/-!
# Matching planes across a first-row segment

Finite inequalities in FLAT_MATCHING.md. The limiting profiles, selection
of packets and comparison of surface measures are treated in the text.
-/

namespace OrourkeSofa.FlatMatching

/-- H is the linear part at the witness, and A is the intercept.
The sample lies near the interior of the segment to that witness. -/
theorem segment (H A θ p E F : ℝ) (hp : 0 ≤ p) (hθ : p ≤ θ)
    (ht : p ≤ 1-θ) (ha : 0 ≤ A) (hf : 0 ≤ F)
    (witness : H-A ≤ F) (sample : A ≤ θ*H+E) :
    p*|H| ≤ E+F ∧ p*A ≤ E+F := by
  have upper : (1-θ)*H ≤ E+F := by linarith only [witness,sample]
  have h₁ := mul_le_mul_of_nonneg_left witness (hp.trans hθ)
  have h₂ := mul_le_mul_of_nonneg_right ht ha
  have h₃ := mul_le_mul_of_nonneg_right (show θ ≤ 1 by linarith) hf
  constructor
  · rcases le_total 0 H with pos | neg
    · rw [abs_of_nonneg pos]
      exact (mul_le_mul_of_nonneg_right ht pos).trans upper
    · rw [abs_of_nonpos neg]
      linarith only [sample,ha,hf,mul_le_mul_of_nonpos_right hθ neg]
  · linarith only [h₁,h₂,h₃,sample]

/-- Displacing an interior sample by w in the positive direction selects
positive slopes even when the witness is on the negative side. -/
theorem strip (θ H A F w s c : ℝ) (ht : 0 ≤ θ) (hu : θ ≤ 1)
    (ha : 0 ≤ A) (hw : 0 < w) (witness : H-A ≤ F)
    (sample : θ*F+c*w ≤ θ*H+w*s-A) : c ≤ s := by
  apply le_of_mul_le_mul_left _ hw
  linarith only [sample,mul_le_mul_of_nonneg_left witness ht,
    mul_le_mul_of_nonneg_right hu ha]

/-- A centered probe can reach twice the opposite flat interval.
Equality in the quadratic majorant forces the tangent inequality. -/
theorem tangent (γ a s : ℝ) (hg : 0 < γ) (hs : 0 < s)
    (test : γ*s^2+2*γ*s*(a-s) ≤ 0) : 2*a ≤ s := by
  apply le_of_mul_le_mul_left _ (mul_pos hg hs)
  linarith only [test]

/-- A long enough probe costs at least the excess in the bottom height. -/
theorem probe (x lam q v E : ℝ) (bottom : x+lam*q ≤ 0)
    (wall : -x+v*q ≤ E) : (v+lam)*q ≤ E := by
  linarith only [bottom,wall]

/-- g and G are the two positive height differences. P and N are the
magnitudes of the selected and opposite slopes in common units. -/
theorem ratio (γ g G P N m : ℝ) (hg : 0 < γ) (hl : 0 ≤ g) (hh : 0 ≤ G)
    (pos : γ*P ≤ m*g) (neg : m*G ≤ γ*N) : P*G ≤ N*g := by
  apply le_of_mul_le_mul_left _ hg
  linarith only [mul_le_mul_of_nonneg_right pos hh,
    mul_le_mul_of_nonneg_right neg hl]

/-- The two height differences give an improvement over the half bound. -/
theorem threshold (b w a z : ℝ) (hb : 0 ≤ b) (ha : 2*a ≤ w)
    (limit : b*(1+w)+z ≤ 1/2) : b*(2+4*a)+2*z ≤ 1 := by
  linarith only [limit,mul_le_mul_of_nonneg_left ha hb]

/-- Size of the offset on the forced quadratic branch. -/
theorem offset (b w z C : ℝ) (h : b*(1+w)+z ≤ 1/2)
    (value : z = (1-b)/2-C) : b*(1/2+w) ≤ C := by
  linarith only [h,value]

/-- The second width stays strictly positive on that branch. -/
theorem width (b C s : ℝ) (hb : 0 ≤ b) (hc : 0 < C) :
    0 < s^2/2-((1-b)*s^2/2-C) := by
  linarith only [hc,mul_nonneg hb (sq_nonneg s)]

#print axioms segment
#print axioms strip
#print axioms tangent
#print axioms probe
#print axioms ratio
#print axioms threshold
#print axioms offset
#print axioms width

end OrourkeSofa.FlatMatching

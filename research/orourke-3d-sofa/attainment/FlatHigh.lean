import SwitchTorque
import Mathlib.Tactic.Ring

/-!
# Pressure at high contacts of the horizontal row

Finite comparisons for FLAT_HIGH.md. We use total weights before any
normalization by the mass of a single packet.
-/

namespace OrourkeSofa.FlatHigh

/-- A horizontal displacement of a sample from the segment to a witness
forces a lower bound on the signed slope. -/
theorem displaced (s u w θ F A H c : ℝ) (hw : 0 < w) (ht : 0 ≤ θ)
    (ht' : θ ≤ 1) (ha : 0 ≤ A) (witness : H-A ≤ F)
    (sample : θ*F+c*u*w ≤ θ*H+s*w-A) : c*u ≤ s := by
  apply le_of_mul_le_mul_left _ hw
  linarith only [sample,mul_le_mul_of_nonneg_left witness ht,
    mul_le_mul_of_nonneg_right ht' ha]

/-- Compare the total cost of larger bands to the displaced strip. -/
theorem bands (u B E c C : ℝ) (hu : 0 ≤ u) (hb : 0 < B)
    (small : C*E^2 ≤ c*B^2) : C*(u/B)*E^2 ≤ c*u*B := by
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hb]
  linarith only [mul_le_mul_of_nonneg_left small hu]

/-- The intermediate scale separates the two ends simultaneously. -/
theorem scales (r u B P ε : ℝ) (hr : 0 < r) (hu : 0 < u) (he : 0 ≤ ε)
    (h : u^2 = r*P*B) (small : r ≤ ε^2*P*B) :
    r ≤ ε*u ∧ u ≤ ε*P*B := by
  have h₁ : r ≤ ε*u := by
    by_contra! bad
    have h₂ := mul_pos (sub_pos.mpr bad) (add_pos_of_pos_of_nonneg hr (mul_nonneg he hu.le))
    linarith only [h₂, mul_le_mul_of_nonneg_left small hr.le,
      congrArg (fun x : ℝ => ε^2*x) h]
  refine ⟨h₁, ?_⟩
  apply le_of_mul_le_mul_left _ hr
  apply le_of_mul_le_mul_left _ hu
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg u),
    congrArg (fun x : ℝ => ε*u*x) h]

/-- In the case of a positive upper third moment the first moment
controls the upper weight, even if the transverse weights are small. -/
theorem upper (s U X Z c C : ℝ) (hs : 0 < s)
    (a : c*s*U ≤ X) (b : X ≤ C*s*Z) : c*U ≤ C*Z := by
  apply le_of_mul_le_mul_left _ hs
  linarith only [a,b]

/-- A possible negative contribution to the third moment from the lower
pairs can be kept as a separate error. -/
theorem moment (Zy Lz Uz err loss : ℝ) (eq : Zy = Lz-Uz)
    (l : -loss ≤ Lz) (u : Uz ≤ err) : -loss-err ≤ Zy := by
  linarith only [eq,l,u]

/-- The high part has a positive fraction of the weight, even though the
weight itself may tend to zero. -/
theorem fraction (Z high H δ Y : ℝ)
    (lower : -δ*Z/2 ≤ Y) (lowHigh : Y ≤ -δ*(Z-high)+H*high) :
    δ*Z ≤ 2*(H+δ)*high := by linarith only [lower,lowHigh]

#print axioms displaced
#print axioms bands
#print axioms scales
#print axioms upper
#print axioms moment
#print axioms fraction

end OrourkeSofa.FlatHigh

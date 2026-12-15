import SwitchTorque
import Mathlib.Tactic.Ring

/-!
# Pressure on a horizontal second row

Finite inequalities used in FLAT_CHARGE.md. The two pressure weights
are not assumed to have positive limits.
-/

namespace OrourkeSofa.FlatCharge
open SwitchTorque

/-- In the absence of upper gates, both transverse errors pay for
any current horizontal component of the lower gate. -/
theorem lower_component (X Z L : V) (k h x z : ℝ)
    (eq : moment X Z L 0 = 0) (hx : |X.2.2-k*X.2.1| ≤ h*x)
    (hz : |Z.1| ≤ h*z) : |k*L.1| ≤ h*(x+z) := by
  obtain ⟨_,a,b⟩ := components X Z L 0 eq
  simp only [Prod.fst_zero] at b
  rw [show k*L.1 = X.2.2-k*X.2.1+Z.1 by rw [a, show L.1 = -X.2.1 by linarith]; ring,
    mul_add]
  exact (abs_add_le _ _).trans (add_le_add hx hz)

/-- The limiting lower component has a prescribed sign. -/
theorem lower_sign (X Z L : V) (k e : ℝ) (eq : moment X Z L 0 = 0)
    (hl : k*L.2.2 < 0) (hz : e*Z.2.1 < 0) : 0 < k*e := by
  have h := (components X Z L 0 eq).1
  simp only [Prod.snd_zero, sub_zero] at h
  rw [h] at hz
  have hp := mul_pos_of_neg_of_neg hl hz
  have he : 0 < (k*e)*L.2.2^2 := by linarith only [hp]
  exact pos_of_mul_pos_left he (sq_nonneg _)

/-- The sign of the third translation term in (7) comes from the
negative unit third component on a Z pair. -/
theorem material_projection (X Z L U : V) (wx ny v j z : ℝ)
    (eq : moment X Z L U = 0) (hz : Z.2.2 = -z) :
    Z.1/wx + ny*Z.2.1 + (-v/j)*Z.2.2 =
    -X.2.2/wx + ny*(L.2.2-U.2.2) + (v/j)*z := by
  obtain ⟨a,b,_⟩ := components X Z L U eq
  rw [a, b, hz, neg_neg, neg_div, neg_mul_neg]

/-- Restrict a limiting supporting line by probing at zero and at
its own slope. -/
theorem support_gap (b p : ℝ) (hp : 0 ≤ p)
    (probe : ∀ u : ℝ, p+(u-1)*(1-b) ≤ u^2/2) :
    b ≤ 1 ∧ b^2/2 ≤ 1/2-p := by
  constructor
  · linarith only [hp, probe 0]
  · linarith only [probe (1-b)]

/-- An approximate version of the probe before taking the limit. -/
theorem support_error (b p r : ℝ)
    (probe : p+((1-b)-1)*(1-b) ≤ (1-b)^2/2+r) :
    b^2/2-r ≤ 1/2-p := by
  linarith only [probe]

/-- Once the height gap is bounded below, small support error
excludes all intermediate margins. -/
theorem positive_margin (b c p r : ℝ) (hc : 0 < c) (hb : c ≤ b)
    (small : r ≤ c^2/4) (est : b^2/2-r ≤ 1/2-p) :
    c^2/4 ≤ 1/2-p := by
  linarith only [small, est, mul_nonneg (sub_nonneg.mpr hb) (add_nonneg (hc.le.trans hb) hc.le)]

/-- At a full width, testing the extreme and an inner equality
traps the signed height gap. -/
theorem inner_extreme (d e D y r : ℝ) (extreme : e*D ≤ d)
    (active : d-r ≤ e*y) : e*(D-y) ≤ r := by
  linarith only [extreme, active]

#print axioms lower_component
#print axioms lower_sign
#print axioms material_projection
#print axioms support_gap
#print axioms support_error
#print axioms positive_margin
#print axioms inner_extreme

end OrourkeSofa.FlatCharge

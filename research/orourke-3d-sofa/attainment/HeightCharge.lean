import SwitchTorque
import Mathlib.Tactic.Ring

/-!
# Scalar and moment calculations for HEIGHT_CHARGE.md

`vanishing_weight` is a calculation in the limiting frame.
The graph comparisons use units T for slopes, γ T for horizontal
coordinates, and γ T² for support values.
-/

namespace OrourkeSofa.HeightCharge
open SwitchTorque

/-- If the second transverse mass vanishes, its weighted vector is zero.
On the first contact line X_z = k X_y. The last two implications encode
the endpoint coordinates when a nonnegative sum has vanished. -/
theorem vanishing_weight (X L U : V) (k j c tx tl tu : ℝ)
    (hk : k ≠ 0) (hj : j ≠ 0) (hc : 0 < c) (hx : 0 ≤ tx)
    (eq : moment X 0 L U = 0) (line : X.2.2 = k * X.2.1)
    (gap : c * tx ≤ |X.2.1|)
    (bottom : L.1 = 0 → L.2.2 = -k * tl)
    (top : U.2.2 = 0 → U.1 = -j * tu)
    (labels : (L = 0 ∧ tl = 0) ∨ (U = 0 ∧ tu = 0)) :
    tx + tl + tu = 0 := by
  obtain ⟨a,b,d⟩ := components X 0 L U eq
  simp only [Prod.fst_zero, Prod.snd_zero, neg_zero] at a b
  have y : X.2.1 = 0 := (mul_eq_zero.mp (line.symm.trans b)).resolve_left hk
  rw [y, abs_zero] at gap
  have x : tx = 0 := le_antisymm (le_of_mul_le_mul_left (by simpa using gap : c*tx ≤ c*0) hc) hx
  rw [y, zero_add] at d
  rcases labels with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · simp only [Prod.fst_zero, Prod.snd_zero, zero_sub, zero_eq_neg] at a d
    have z : tu = 0 := (mul_eq_zero.mp ((top a).symm.trans d)).resolve_left (neg_ne_zero.mpr hj)
    simp [x,h,z]
  · simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at a d
    have z : tl = 0 := (mul_eq_zero.mp ((bottom d.symm).symm.trans a.symm)).resolve_left
      (neg_ne_zero.mpr hk)
    simp [x,h,z]

/-- The supporting plane with a large margin beats the centered quadratic
by a fixed amount on a whole horizontal interval, for either slope sign. -/
theorem excess (u r E : ℝ) (lo : 3/2 ≤ r) (hi : r ≤ 5/2)
    (test : r - 1/2 ≤ u*r - 15/16*u^2 + 2*E) : 1/6 ≤ E := by
  linarith only [test, hi, sq_nonneg (u-8*r/15),
    mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

/-- A much larger absolute slope automatically passes the large-margin
threshold used to choose the last slope. -/
theorem large_slope (w A F : ℝ) (hw : 16 ≤ w)
    (bound : A ≤ 5/2*w + w^2/32) (norm : 15/16*w^2 ≤ F) :
    3/4*w^2 ≤ F-A := by
  linarith only [bound, norm, mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ w by linarith)]

/-- If a slope reaches the upper cutoff P', testing at the far end of
the height interval leaves insufficient room for either tilt sign. -/
theorem cutoff (s T B c K J P' : ℝ) (sp : P' ≤ s) (pp : 0 < P')
    (bp : 0 < B) (cp : 0 < c)
    (small : K*T ≤ c*P'*B/4) (flat : J ≤ c*P'^2/4)
    (test : c*s^2*B ≤ K*T*s + J*B) : False := by
  have pos := pp.trans_le sp
  have a := mul_le_mul_of_nonneg_right small pos.le
  have b := mul_le_mul_of_nonneg_right flat bp.le
  have d := mul_le_mul_of_nonneg_right sp (mul_nonneg (mul_nonneg cp.le bp.le) pos.le)
  have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pp.le sp 2) (mul_nonneg cp.le bp.le)
  linarith only [test, a, b, d, e, mul_pos (mul_pos cp (sq_pos_of_pos pos)) bp]

/-- An area comparison is incompatible with the small opposite height.
The positive common slope T can be arbitrarily small. -/
theorem incompatible (T B M c C : ℝ) (ht : 0 < T) (hb : 0 < B) (hc : 0 < c)
    (height : C*M ≤ c*B/2) (area : c*T*B ≤ C*T*M) : False := by
  linarith only [mul_le_mul_of_nonneg_left height ht.le, area, mul_pos (mul_pos hc ht) hb]

#print axioms vanishing_weight
#print axioms excess
#print axioms large_slope
#print axioms cutoff
#print axioms incompatible

end OrourkeSofa.HeightCharge

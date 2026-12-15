import SwitchTorque
import Mathlib.Tactic.Ring

/-!
# Scalar comparisons for excluding a single horizontal line

The geometry, the end measure and the graph integrals leading to these
inequalities are in REVERSE_HEIGHTS.md, REVERSE_FLUX.md and FLAT_EXCLUSION.md.
-/

namespace OrourkeSofa.FlatExclusion

/-- Squared patch estimates with the denominators T² cleared. -/
theorem crossing (T r c C : ℝ) (hr : 0 < r) (small : C*T^3 < c)
    (area : c*r^4 ≤ C*(T*r)^3*r) : False := by
  linarith only [area,mul_lt_mul_of_pos_right small (pow_pos hr 4)]

/-- Squaring the area test for an interval of length w gives a cubic
bound after cancellation. No lower bound on w/L is needed. -/
theorem short (S w L C : ℝ) (hs : 0 < S) (hw : 0 < w)
    (area : S*(S*w^2)^2 ≤ C^3*(S^2*L)^3*w) : w ≤ C*S*L := by
  by_contra! bad
  have key : (C*S*L)^3 < w^3 := by
    rcases le_or_gt 0 (C*S*L) with h | h
    · exact pow_lt_pow_left₀ bad h (by decide)
    · have neg := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (C*S*L)) h.le
      linarith only [neg, pow_pos hw 3]
  linarith only [area, mul_lt_mul_of_pos_left key (mul_pos (pow_pos hs 3) hw)]

/-- A common small factor contradicts the sum of the interval lengths. -/
theorem sum_lengths (P L C : ℝ) (hl : 0 < L) (small : 2*C*P < 1)
    (bound : L ≤ 2*C*P*L) : False := by
  linarith only [bound,mul_lt_mul_of_pos_right small hl]

/-- Limiting velocity of the lower gate for the correction x' = x − Jw.
The gate point has first coordinate zero and the bottom point has X > 0. -/
theorem lower_rate (k σ X : ℝ) (sign : σ*k < 0) (bottom : 0 < X) :
    0 < σ*k*(0-X) := mul_pos_of_neg_of_neg sign (sub_neg.mpr bottom)

/-- Orthogonality is preserved by recomputing the second slope. -/
theorem slope_change (t d k e b h z : ℝ) :
    let c := d-k*t
    let v := t+e*c
    let v' := t+h+(e+b)*(d+z-k*(t+h))
    v'-v = h+b*c+(e+b)*(z-k*h) := by dsimp; ring

/-- The two probes control q even when the displacement x is nonzero. -/
theorem bottom_box (s C q x R : ℝ) (hs : 0 < s)
    (endpt : x ≤ C*s*|q|) (test : 2*C*s*|q| ≤ x+s*R) : C*|q| ≤ R := by
  apply le_of_mul_le_mul_left _ hs
  linarith only [endpt,test]

/-- Passing from lower mass to first transverse mass on a short interval. -/
theorem interval (s w ρ C X B : ℝ) (hs : 0 < s) (hc : 0 ≤ C) (hr : 0 ≤ ρ)
    (projection : s*w^2 ≤ X) (weight : X ≤ C*s^2*B)
    (endpts : B ≤ C*s*ρ^2) : w ≤ C*s*ρ := by
  by_contra! bad
  have h := pow_lt_pow_left₀ bad (by positivity) (show (2 : ℕ) ≠ 0 by decide)
  linarith only [projection,weight,mul_le_mul_of_nonneg_left endpts (mul_nonneg hc (sq_nonneg s)),
    mul_lt_mul_of_pos_left h hs]

/-- Cancel the area of the common rectangle, however thin. -/
theorem incompatible (P r L m c C K : ℝ) (hp : 0 < P) (hr : 0 < r)
    (hl : 0 < L) (hc : 0 ≤ C) (small : C*P*K < c)
    (modulus : m ≤ K*L) (areas : c*r*L ≤ C*P*r*m) : False := by
  linarith only [areas,mul_le_mul_of_nonneg_left modulus (mul_nonneg (mul_nonneg hc hp.le) hr.le),
    mul_lt_mul_of_pos_right small (mul_pos hr hl)]

#print axioms crossing
#print axioms short
#print axioms sum_lengths
#print axioms lower_rate
#print axioms slope_change
#print axioms bottom_box
#print axioms interval
#print axioms incompatible

end OrourkeSofa.FlatExclusion

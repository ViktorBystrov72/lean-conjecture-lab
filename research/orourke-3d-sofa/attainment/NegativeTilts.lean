import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar comparisons for the two lifted boundaries

The end cut and the component construction are described in NEGATIVE_TAIL.md.
Here the error parameter in the projection estimate is relative to the
magnitude of the negative tilt, not to the smaller lift.
-/

namespace OrourkeSofa.NegativeTilts

/-- A point removed by an end cut lies in the indicated strip in X. -/
theorem strip (M t s X β D C e Y : ℝ) (hm : 0 < M) (ht : 0 < t)
    (hs : M*s ≤ t) (hp : 0 ≤ D+C) (hy : 0 ≤ Y)
    (cost : Y + t*(X-β) ≤ (D+C)*s + e*t) :
    X-β ≤ (D+C)/M + e := by
  have sc : s ≤ t/M := (le_div_iff₀ hm).2 (by linarith)
  apply le_of_mul_le_mul_left _ ht
  calc
    t*(X-β) ≤ (D+C)*(t/M)+e*t := by
      linarith only [hy, cost, mul_le_mul_of_nonneg_left sc hp]
    _ = t*((D+C)/M+e) := by ring

/-- A strip loss quadratic in the lift fraction fits in a linear budget. -/
theorem budget (γ a C D G : ℝ) (hg : 0 < γ) (h : γ ≤ 1/2)
    (price : 4*D*(D+C)*a*γ < G) (gain : 0 < G) :
    2*D*(D+C)*a*γ/(1-γ) < G := by
  rw [div_lt_iff₀ (by linarith : 0 < 1-γ)]
  linarith only [price, mul_le_mul_of_nonneg_left h gain.le]

/-- A negative seam maps to a single position. -/
theorem seam (d u r N x : ℝ) (h : x=d*u-N*r) :
    x+d*(r-u)=(d-N)*r := by
  rw [h]
  ring

/-- A transverse margin required at an image persists at its source. -/
theorem margin (d A u r N Q : ℝ) (le : A ≤ d) (ord : u ≤ r) :
    A*r-Q-(d-N)*r ≤ A*u-Q-(d*u-N*r) := by
  linarith only [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr ord)]

/-- At small levels the supremum giving the curved lift can be restricted
to denominators at least half of the largest denominator. -/
theorem restrict (a b t u P Q : ℝ)
    (pa : 0 < a) (pb : 0 < b) (hb : 2*b ≤ a)
    (pt : 0 < t) (small : 4*u ≤ t) (hP : P ≤ u) (hQ : -u ≤ Q) :
    (P-t)/b < (Q-t)/a := by
  rw [div_lt_div_iff₀ pb pa]
  linarith only [mul_le_mul_of_nonpos_right hb (show P-t ≤ 0 by linarith),
    mul_lt_mul_of_pos_right (show 2*(P-t) < Q-t by linarith) pb]

/-- The support function in the lift is uniformly Lipschitz. -/
theorem lift (a b u s t v : ℝ)
    (pa : 0 < a) (hb : a ≤ 2*b) (ord : u ≤ s) (hv : v ≤ 1) :
    (s*v-t)/b - (u*v-t)/b ≤ 2*(s-u)/a := by
  have pb : 0 < b := by linarith
  rw [← sub_div, div_le_div_iff₀ pb pa]
  linarith only [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr ord),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv
      (sub_nonneg.mpr ord)) pa.le]

/-- A positive gap from an upper contact forces a negative tilt even if
the original level is much smaller than the rim level. -/
theorem negative (x a U H u g : ℝ)
    (pa : 0 < a) (ha : a ≤ 1) (hu : 0 ≤ u) (bound : U ≤ H)
    (pg : 0 < g) (gap : g ≤ u*(U-H)-a*x) :
    x ≤ -g := by
  have h : a*x ≤ -g := by
    linarith only [gap, mul_nonpos_of_nonneg_of_nonpos hu (sub_nonpos.mpr bound)]
  have nx : x ≤ 0 := by
    by_contra! pos
    linarith only [h, pg, mul_pos pa pos]
  linarith only [h, mul_le_mul_of_nonpos_right ha nx]

/-- The least threshold gives simultaneous protection at every other one. -/
theorem curved (L H b t u s X : ℝ) (hb : L ≤ b) (h : u ≤ s) :
    t-(b-L)*s-X ≤ t-(b-L)*u-X ∧
      ((t-(H-L)*s) - (t-(H-L)*u) = -(H-L)*(s-u)) := by
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h)]
  · ring

#print axioms strip
#print axioms budget
#print axioms seam
#print axioms margin
#print axioms restrict
#print axioms lift
#print axioms negative
#print axioms curved

end OrourkeSofa.NegativeTilts

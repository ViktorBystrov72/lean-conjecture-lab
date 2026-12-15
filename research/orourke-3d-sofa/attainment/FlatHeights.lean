import SwitchTorque
import Mathlib.Tactic.Ring

/-!
# Two probe scales in a gap

Finite estimates used in FLAT_HEIGHTS.md. All variables are real.
The contact law, the definition of the inverse height and the limiting
arguments are handled in the accompanying text.
-/

namespace OrourkeSofa.FlatHeights

/-- Bound the distance from the inner contact line using both signs. -/
theorem probes (x q u v r : ℝ) (hu : 0 < u) (hx : x ≤ v)
    (hp : -x+u*q ≤ u*r) (hm : -x-u*q ≤ u*r) : |q| ≤ v/u+r := by
  rw [abs_le, neg_le, ← sub_le_iff_le_add, ← sub_le_iff_le_add,
    le_div_iff₀ hu, le_div_iff₀ hu]
  constructor <;> linarith only [hx,hp,hm]

/-- Projected pairwise areas for the small box with sides S E, S² E, E. -/
theorem box (s e : ℝ) (hs : 0 ≤ s) (hu : s ≤ 1) :
    (s*e)*(s^2*e)+(s*e)*e+(s^2*e)*e ≤ 3*s*e^2 := by
  have h := mul_nonneg (mul_nonneg hs (sq_nonneg e)) (sub_nonneg.mpr hu)
  linarith only [h, mul_nonneg hs h]

/-- A height derivative is bounded using a maximum over a closed set
that includes the points of the height axis. -/
theorem axis (v T p C : ℝ) (hc : 0 ≤ C) (hp : p ≤ C*v^2) (hv : |v| ≤ T) :
    p ≤ C*T^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg v) hv 2
  rw [sq_abs] at h
  exact hp.trans (mul_le_mul_of_nonneg_left h hc)

/-- At a large slope one obtains an upper bound of order T/B by using
an endpoint whose value is controlled at the scale T itself. -/
theorem far (s T B c C : ℝ) (ht : 0 < T) (hs : T ≤ s)
    (small : B ≤ 1) (hc : 0 ≤ C)
    (test : c*s^2*B ≤ C*T*s+C*T^2*B) : c*s*B ≤ 2*C*T := by
  apply le_of_mul_le_mul_left _ (ht.trans_le hs)
  linarith only [test, mul_le_mul_of_nonneg_left small (mul_nonneg hc (sq_nonneg T)),
    mul_le_mul_of_nonneg_left hs (mul_nonneg hc ht.le)]

/-- Estimate the two contributions to the rectangle separately. -/
theorem rectangle (t B L R c C : ℝ) (ht : 0 < t) (hb : 0 < B) (hc : 0 < c)
    (small : C*L ≤ c*B/4) (gap : C*R^2 ≤ c*B^2/4)
    (area : c*t*B ≤ C*t*L+C*(t/B)*R^2) : False := by
  have term : C*(t/B)*R^2 ≤ c*t*B/4 := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hb]
    linarith only [mul_le_mul_of_nonneg_left gap ht.le]
  linarith only [area,term,mul_le_mul_of_nonneg_left small ht.le,
    mul_pos (mul_pos hc ht) hb]

/-- The dyadic length bound keeps the factor r L. -/
theorem increment (s w E : ℝ) (hs : 0 < s) (he : 0 ≤ E)
    (area : s*w^2 ≤ s*E^2) : w ≤ E := by
  have h := le_of_mul_le_mul_left area hs
  by_contra! a
  linarith only [h, mul_pos (sub_pos.mpr a) (add_pos_of_pos_of_nonneg (he.trans_lt a) he)]

/-- The threshold b = 1/2 belongs to the favorable side. -/
theorem coefficient (b d e : ℝ) (h : 1/2 ≤ b) (hd : 0 ≤ d)
    (limit : b*d ≤ 1/2+e) : -2*e ≤ 1-d := by
  linarith only [limit,mul_le_mul_of_nonneg_right h hd]

/-- A probe on the slope sign absorbs the negative part of t q. -/
theorem same (x lam u c E : ℝ) (hu : u ≤ 0) (hc : lam ≤ 1-c)
    (bottom : x+lam*u ≤ 0) (probe : -x-u ≤ E) : c*(-u) ≤ E := by
  linarith only [bottom,probe,mul_le_mul_of_nonpos_right hc hu]

/-- On the other side a short probe suffices when the coefficient is
only slightly negative. -/
theorem other (x lam u v E : ℝ) (hu : 0 ≤ u) (hc : -v/2 ≤ lam)
    (bottom : x+lam*u ≤ 0) (probe : -x+v*u ≤ E) : v*u ≤ 2*E := by
  linarith only [bottom,probe,mul_le_mul_of_nonneg_right hc hu]

/-- Cancellation on the first graph does not need any lower bound on L. -/
theorem incompatible (P L r C m c : ℝ) (hp : 0 < P) (hl : 0 < L) (hc : 0 < c)
    (small : C*r*m ≤ c*L/4) (boxCost : C*P^2*r^2 ≤ c/4)
    (area : c*P*L^2 ≤ C*P*r*L*m+C*P^3*(r*L)^2) : False := by
  have h := mul_pos hp hl
  have g := mul_pos h hl
  linarith only [area,mul_le_mul_of_nonneg_left small h.le,
    mul_le_mul_of_nonneg_left boxCost g.le,mul_pos hc g]

#print axioms probes
#print axioms box
#print axioms axis
#print axioms far
#print axioms rectangle
#print axioms increment
#print axioms coefficient
#print axioms same
#print axioms other
#print axioms incompatible

end OrourkeSofa.FlatHeights

import SmallMargin

/-!
# Trimming the tube end for a single moving row

Scalar steps of END_TRANSFER.md. Geometric rates, compactness,
volume on lines and the chord identity are used in the written proof.
-/

namespace OrourkeSofa.EndTransfer

/-- A gate point b further than unit width from the outer point o
and a positive intermediate projection of b − m locate the end point m.
Here a and b denote the original projections of o − m and o − b. -/
theorem projections (a b p W C : ℝ) (fail : 1 < b) (width : a ≤ 1+C*W)
    (positive : 0 < p) (close : p ≤ a-b+C*W) :
    1-C*W < a ∧ -C*W < a-b ∧ a-b < C*W := by
  constructor
  · linarith only [positive,close,fail]
  constructor
  · linarith only [positive,close]
  · linarith only [width,fail]

/-- Convert the lower bound for the unit normal to the inequality in
chart coordinates. Here w is its unnormalized length and F = w − 1. -/
theorem end_cut (X u Q d l F A a w E : ℝ) (hw : 0 < w) (norm : w = 1+F)
    (bound : 1-E < a) (formula : w*a = 1+A-X-u*Q-d*l)
    (tilt : -E ≤ d*l) (margin : A ≤ F) (unit : w ≤ 2) (pos : 0 ≤ E) :
    -3*E < -X-u*Q := by
  linarith only [mul_lt_mul_of_pos_left bound hw,formula,tilt,margin,norm,
    mul_le_mul_of_nonneg_right unit pos]

/-- Changing the lower support to protect a witness leaves every old
point above the old minimum within the same error of the new support. -/
theorem height_support (oldMin newMin witness y err : ℝ)
    (definition : newMin = max oldMin (witness-1))
    (valid : oldMin ≤ y) (height : witness-oldMin ≤ 1+err) (pos : 0 ≤ err) :
    newMin ≤ y+err := by
  rw [definition]
  exact max_le (by linarith only [valid,pos]) (by linarith only [valid,height])

/-- On a line the height cut at the higher lost point also tests
the lower point. This controls the diameter of all the losses. -/
theorem lost_line (lo hi a b H err : ℝ) (rate : hi-lo ≤ 2*(b-a))
    (lost : b < H) (room : H ≤ a+err) : hi-lo < 2*err := by
  linarith only [rate,lost,room]

/-- Scaling the general cost to the lower end of the change. -/
theorem initial (r C V : ℝ) (loss : V ≤ C*(4*r)^4*r^3) : V ≤ 256*C*r^7 := by
  linarith only [loss]

/-- The two contributions to the variance divided by a length of order
r both fit the squared target. The upper join h can be much larger. -/
theorem budget (r ρ h : ℝ) (hr : 0 ≤ r) (small : r ≤ 1) (hh : 0 ≤ h)
    (upper : h ≤ 1) (lo : r^2 ≤ ρ) (hi : ρ ≤ r) :
    r^7+h^4*ρ^3 ≤ 2*r*ρ^2 := by
  have hp := le_trans (sq_nonneg r) lo
  have h4 : h^4 ≤ 1 := by simpa using pow_le_pow_left₀ hh upper 4
  have r2 : r^2 ≤ 1 := by simpa using pow_le_pow_left₀ hr small 2
  have h6 := mul_le_mul_of_nonneg_right r2 (pow_nonneg hr 4)
  have h5 := pow_le_pow_left₀ (sq_nonneg r) lo 2
  have h3 := mul_le_mul_of_nonneg_right hi (sq_nonneg ρ)
  linarith only [mul_le_mul_of_nonneg_left h6 hr, mul_le_mul_of_nonneg_left h5 hr,
    h3, mul_le_mul_of_nonneg_right h4 (pow_nonneg hp 3)]

/-- Compare the means near the two ends with the mean on the whole chord. -/
theorem means (left right m r E : ℝ) (hr : 0 < r) (he : 0 ≤ E)
    (small : left ≤ E) (first : r*(m-left)^2 ≤ r*E^2)
    (last : r*(right-m)^2 ≤ r*E^2) : right ≤ 3*E := by
  have bound (x : ℝ) (sq : r*x^2 ≤ r*E^2) : x ≤ E := by
    by_contra! bad
    exact not_lt_of_ge sq (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ bad he (by decide)) hr)
  linarith only [bound _ first,bound _ last,small]

#print axioms projections
#print axioms end_cut
#print axioms height_support
#print axioms lost_line
#print axioms initial
#print axioms budget
#print axioms means

end OrourkeSofa.EndTransfer

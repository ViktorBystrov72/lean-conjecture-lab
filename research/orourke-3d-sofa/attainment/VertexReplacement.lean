import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Estimates for changing separated longitudes

The geometric construction, the section integration and the counting of
exceptional projections are in VERTEX_REPLACEMENT.md. These are scalar
bounds for the reflected loss, the angular replacement and the area gain.
-/

namespace OrourkeSofa.VertexReplacement

/-- A single reflected comparison detects the whole union of lost points. -/
theorem reflected (z Y t h F E E' : ℝ)
    (base : z ≤ F) (ht : 0 ≤ t) (small : t ≤ 3*h)
    (lost : F < z + t*Y) (test : z + 3*h*Y ≤ F + E)
    (test' : z + 6*h*Y ≤ F + E') :
    0 < Y ∧ 3*h*Y < E' ∧ F < z + 3*h*Y ∧ z + 3*h*Y ≤ F + E := by
  have pos : 0 < Y := by
    by_contra! hn
    linarith only [base,lost,mul_nonpos_of_nonneg_of_nonpos ht hn]
  have above : F < z + 3*h*Y := by
    linarith only [lost, mul_le_mul_of_nonneg_right small pos.le]
  exact ⟨pos, by linarith only [above,test'], above, test⟩

/-- The second directional derivative has a strict sign on a short cone.
Here p and q are absolute coordinate increments. -/
theorem curvature (p q k K c H : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hK : 0 ≤ K) (cone : q ≤ k*p) (margin : K*(2*k+k^2) ≤ c)
    (bound : H ≤ -2*c*p^2 + K*(2*p*q+q^2)) : H ≤ -c*p^2 := by
  have cross := mul_le_mul_of_nonneg_left cone hp
  have square := mul_self_le_mul_self hq cone
  have aux : 2*p*q+q^2 ≤ (2*k+k^2)*p^2 := by
    linarith only [cross,square]
  linarith only [bound,mul_le_mul_of_nonneg_left aux hK,
    mul_le_mul_of_nonneg_right margin (sq_nonneg p)]

/-- Evaluate the new plane on an arbitrary old point. -/
theorem interpolate (L M G H w w0 l slack : ℝ)
    (hl : 0 ≤ l) (hu : l ≤ 1) (left : L ≤ G) (right : M ≤ H)
    (gain : (1-l)*G + l*H + slack ≤ w - w0) :
    (1-l)*L + l*M + slack ≤ w - w0 := by
  linarith only [gain, mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left right hl]

/-- A plane arriving from a different square must have moved far enough
for the concavity gap to apply there too. -/
theorem arriving (d a l p : ℝ) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hl : 0 ≤ l) (hu : l ≤ 1/2) (large : d/2 ≤ p) (travel : a ≤ 2*l*p) :
    a*d/8 ≤ l*(1-l)*p^2 := by
  have first := mul_le_mul_of_nonneg_left large ha
  have second := mul_le_mul_of_nonneg_right travel hp
  have third := mul_le_mul_of_nonneg_left hu (mul_nonneg hl (sq_nonneg p))
  linarith only [first,second,third]

/-- Compare endpoints of a line segment using an almost active minorant. -/
theorem increment (F G q p b a l τ : ℝ) (hl : 0 < l)
    (gap : q + a/2 ≤ p) (step : 4*τ = l*a)
    (minorant : F + l*p - τ ≤ G) (secant : G ≤ F + l*b) :
    q + a/4 ≤ b := by
  apply le_of_mul_le_mul_left _ hl
  linarith only [step, minorant, secant, mul_le_mul_of_nonneg_left gap hl.le]

/-- Rearrange the comparison in units of the scaled projected area.
Write u = h^(1/3) and τ = c*d*u. -/
theorem mass (m bad d u c K : ℝ) (hd : 0 < d) (hu : 0 < u) (hc : 0 < c)
    (discard : bad*d^2 ≤ K*c*d*u) (volume : c*d*u*(m/2-bad) ≤ K*u^2) :
    c*d*m ≤ 2*K*(1+c^2)*u := by
  have loss : bad*d ≤ K*c*u := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [discard]
  apply le_of_mul_le_mul_left _ hu
  linarith only [volume, mul_le_mul_of_nonneg_left loss (mul_pos hc hu).le]

#print axioms reflected
#print axioms curvature
#print axioms interpolate
#print axioms arriving
#print axioms increment
#print axioms mass

end OrourkeSofa.VertexReplacement

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Estimates for a cut ending at the last used slope

The local hypotheses and the volume argument are in ONE_ENDPOINT.md and
EXTERIOR_SLOPES.md. Horizontal coordinates on the two hulls use reflection
on the second hull, so the conditional means add.
-/

namespace OrourkeSofa.EndpointCut

/-- An exterior slope with a small positive aperture cannot give a
large positive first mean on the vertex side. -/
theorem exterior (t u A A' : ℝ) (tp : 0 < t)
    (u₀ : 0 ≤ u) (u₁ : u ≤ 1/10) (balance : A+A' ≤ u*t)
    (circle : A' < 0 → A'^2/2 ≤ (1+u^2)*t^2) :
    A ≤ 2*t := by
  have usq : u^2 ≤ 1/100 := by
    linarith only [mul_nonneg (sub_nonneg.mpr u₁) (add_nonneg u₀ (show (0:ℝ) ≤ 1/10 by norm_num))]
  by_contra! bad
  have a : A' < -19*t/10 := by
    linarith only [balance, bad, mul_le_mul_of_nonneg_right u₁ tp.le]
  have b := circle (by linarith)
  have lower : 0 < (-19*t/10-A')*(-19*t/10-A') := by
    exact mul_pos (sub_pos.mpr a) (sub_pos.mpr a)
  linarith only [b, lower, mul_lt_mul_of_pos_right a tp,
    mul_le_mul_of_nonneg_right usq (sq_nonneg t), sq_nonneg t]

/-- Moving to the left along the new comparison also requires a
vertical correction if the supporting first slope is positive. -/
theorem tilted (s t e X A b B F z : ℝ) (tilt : 0 ≤ t)
    (bound : s ≤ e*t) (left : A ≤ X) (raise : b ≤ B-e*(X-A))
    (support : z+s*A+t*B ≤ -F+s*X+t*b) : z ≤ -F := by
  linarith only [support, mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr left),
    mul_le_mul_of_nonneg_left raise tilt]

/-- The upper mean cannot have the required support height if the
thin band below the chosen label has too little projected area.
The error budget here is one tenth of t². -/
theorem depth (t z sx B C F : ℝ) (tp : 0 < t) (contact : z+sx+t*B=C)
    (required : 2*t^2/5 ≤ C) (horizontal : sx ≤ t^2/40+t^2/20)
    (graph : t*(B-t/8)-t^2/20 ≤ F) (test : z ≤ -F) : False := by
  linarith only [contact, required, horizontal, graph, test, sq_pos_of_pos tp]

/-- A reflected mean a positive distance to the left of the circular
tangency forces a lower bound on its second coordinate. -/
theorem reflected (t h e B : ℝ) (hp : 0 < h)
    (small : t ≤ h) (gap : e^2*h^2/2 ≤ t*B) (nonneg : 0 ≤ B) :
    e^2*h/2 ≤ B := by
  apply le_of_mul_le_mul_left _ hp
  linarith only [gap, mul_le_mul_of_nonneg_right small nonneg]

/-- Testing that same mean at the top. The constants c and K include
the fixed lower bound on the second coordinate and the chord errors. -/
theorem top (c K h v E : ℝ) (vp : 0 < v)
    (small : 4*(K+c)*v ≤ c*h) (cost : c*v*(h-v)-K*v^2 ≤ E) :
    3*c*v*h/4 ≤ E := by
  linarith only [cost, mul_le_mul_of_nonneg_left small vp.le]

/-- Loss of an upper sample on the inserted vertical is localized
using the retained top and the bottom. -/
theorem lost (h t e Y z pX : ℝ) (tp : 0 < t) (ht : t < h)
    (bottom : z+pX ≤ 0) (violation : -e*h*t < z+pX+t*Y)
    (compare : (h-t)*Y < h*(h-t)) :
    -e*h < Y ∧ Y < h := by
  constructor
  · apply lt_of_mul_lt_mul_left _ tp.le
    linarith
  · apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr ht.le)
    linarith

/-- Using an actual slope at each replaced height bounds the
reduction from the true support. The variable E is the excess
of the reflected support at the inserted slope. -/
theorem thickness (p s X K C W W' E err : ℝ) (order : p ≤ s)
    (left : -K ≤ X) (actual : C ≤ W'+(p-s)*X)
    (smooth : W' ≤ W+err) :
    C-(W-E) ≤ err+E+(s-p)*K := by
  linarith only [actual, smooth, mul_le_mul_of_nonneg_left left (sub_nonneg.mpr order)]

/-- A surviving plane, with its constant optionally lowered by e,
leaves a gap estimated from a neighbor to the left. -/
theorem neighbor (X L z z' s u C e R d : ℝ) (left : d ≤ X-L)
    (room : 0 ≤ d) (slope : R ≤ s-u) (rp : 0 ≤ R)
    (sample : z+s*X ≤ z'+s*L) (support : z'+u*L ≤ C) :
    R*d-e ≤ C-e-(z+u*X) := by
  linarith only [sample, support, mul_le_mul_of_nonneg_left left rp,
    mul_le_mul_of_nonneg_right slope (add_nonneg room (sub_nonneg.mpr left))]

/-- The two interpolation weights give r = b * a * h. -/
theorem interpolate (a b h r L c C C₁ C₂ : ℝ)
    (ap : 0 ≤ a) (bp : 0 ≤ b) (height : h=L*r)
    (base : b*(a*h)=r)
    (first : C ≤ (1/2-c)*h^2) (second : C₁ ≤ a*C)
    (third : C₂ ≤ b*C₁) : C₂ ≤ L*(1/2-c)*r^2 := by
  calc
    C₂ ≤ b*(a*((1/2-c)*h^2)) := third.trans <| mul_le_mul_of_nonneg_left
      (second.trans <| mul_le_mul_of_nonneg_left first ap) bp
    _ = (b*(a*h))*((1/2-c)*h) := by ring
    _ = _ := by rw [base, height]; ring

#print axioms exterior
#print axioms tilted
#print axioms depth
#print axioms reflected
#print axioms top
#print axioms lost
#print axioms thickness
#print axioms neighbor
#print axioms interpolate

end OrourkeSofa.EndpointCut

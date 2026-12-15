import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scalar checks for the ordered threshold edges

The weak outer witnesses, the material variation and the two interval covers
are separate arguments. The test at an end point is used in PLANAR_GATE.md.
The other inequalities are used in ORDERED_EDGES.md and EDGE_TIES.md.
-/

namespace OrourkeSofa.OrderedEdges

/-- At the low end the first alternative fails strictly. -/
theorem companion (a b X q e : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hx : 0 ≤ X)
    (gate : 0 ≤ -a*X+b*(-1) ∨ e ≤ q) : e ≤ q := by
  rcases gate with h | h
  · linarith only [h, hb, mul_nonneg ha hx]
  · exact h

/-- Use any point on the low end to bound the length of the other part
of a section, including after a reversal of the transverse coordinate. -/
theorem end_section (a b c d e X T q h h₀ β : ℝ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : X ≤ 1) (ht : T = b*X-a)
    (change : c*q-d*h₀ = T) (wall : h₀ ≤ 1-β) (used : e ≤ q) :
    c*e-d*h ≤ b-a+d*(1-β-h) := by
  linarith only [ht, change, mul_le_mul_of_nonneg_left hx hb,
    mul_le_mul_of_nonneg_left wall hd, mul_le_mul_of_nonneg_left used hc]

/-- The slab bound forces a positive lower bound on the cosine. -/
theorem cosine (a c d V : ℝ) (ha : 0.675 ≤ a) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hv : 1.9294 ≤ V) (slab : a*d*V ≤ 1)
    (circle : c^2+d^2=1) : d < 0.769 ∧ 0.639 < c := by
  have dmax : d < 0.769 := by
    by_contra! h
    have h₁ := mul_le_mul ha h (by norm_num : (0:ℝ) ≤ 0.769)
      (show 0 ≤ a by linarith only [ha])
    have h₂ := mul_le_mul h₁ hv (by norm_num : (0:ℝ) ≤ 1.9294)
      (mul_nonneg (show 0 ≤ a by linarith only [ha]) hd)
    linarith only [slab, h₂]
  refine ⟨dmax, ?_⟩
  by_contra! h
  linarith only [circle, mul_self_le_mul_self hc h, mul_self_le_mul_self hd dmax.le]

/-- Integrating the positive part with an affine nonnegative majorant
gives this final scalar comparison on steep inclinations. -/
theorem steep (a V : ℝ) (ha : 0.675 ≤ a) (hv : 1.9294 ≤ V)
    (area : a*V ≤ 1+0.738/(2*0.639)*(0.063^2+0.063*0.769+0.769^2/3)) :
    False := by
  linarith only [area, mul_le_mul ha hv (by norm_num : (0:ℝ) ≤ 1.9294)
    (show 0 ≤ a by linarith only [ha])]

/-- An unconditional normal without a transverse component passes
the displacement test even when the two outer witnesses coincide. -/
theorem unconditional (A B X : ℝ) (outer : 0 ≤ A)
    (low : 0 ≤ A*X-B) (hx : X ≤ 1) : 0 ≤ A-B := by
  linarith only [low, mul_le_mul_of_nonneg_left hx outer]

/-- An active branch pointing out in the first coordinate cannot be
horizontal in U with a nonpositive axial coefficient. -/
theorem planar (A B X y : ℝ) (ha : A < 0) (hb : B ≤ 0)
    (unit : A^2 + B^2 = 1) (hx : 0 ≤ X) (hy : -1 ≤ y) :
    A*X+B*y < 1 := by
  have h : -1 < B := by
    by_contra! h
    linarith only [unit, pow_pos (neg_pos.mpr ha) 2,
      mul_nonneg (show 0 ≤ -1-B by linarith only [h])
        (show 0 ≤ 1-B by linarith only [hb])]
  linarith only [h, mul_nonpos_of_nonpos_of_nonneg ha.le hx,
    mul_le_mul_of_nonpos_left hy hb]

/-- The movement of the two material witnesses pays the entire roll
increment on an ordered pair. The same calculation uses either order. -/
theorem pair (l r z w D gap b o : ℝ)
    (hl : 0 ≤ l) (hr : l ≤ r) (hz : z ≤ 1) (hw : 0 ≤ w)
    (hd : 0 ≤ D) (hg : 0 ≤ gap) (moved : 1 ≤ b-o) :
    l*(z-w-D*gap)+r*(o-b) ≤ 0 := by
  linarith only [hr, mul_le_mul_of_nonneg_left hz hl, mul_nonneg hl hw,
    mul_nonneg hl (mul_nonneg hd hg), mul_le_mul_of_nonneg_left moved (hl.trans hr)]

/-- Outside a thin strip the extra decrease in partial tilt covers the
height increment of an exceptional field. -/
theorem height (M c D x δ : ℝ) (change : δ ≤ M+c)
    (outside : M+c ≤ D*x) : δ-D*x ≤ 0 := by
  linarith only [change, outside]

/-- A possible limiting height normal together with the remaining
compulsory normals would annihilate every tangent direction. -/
theorem tangent (x y t A D C : ℝ) (ha : 0 < A) (hd : 0 < D)
    (hx : 0 ≤ x) (hy : y ≤ 0) (rest : 0 ≤ -A*x+D*y)
    (side : |t| ≤ C*(x+|y|)) : x = 0 ∧ y = 0 ∧ t = 0 := by
  have h₁ : x = 0 := by
    apply le_antisymm _ hx
    apply le_of_mul_le_mul_left _ ha
    linarith only [rest, mul_nonpos_of_nonneg_of_nonpos hd.le hy]
  have h₂ : y = 0 := by
    apply le_antisymm hy
    apply le_of_mul_le_mul_left _ hd
    linarith only [rest, mul_nonneg ha.le hx]
  rw [h₁, h₂, abs_zero, add_zero, mul_zero] at side
  exact ⟨h₁, h₂, abs_nonpos_iff.mp side⟩

/-- Once the signed roll t lies between u/2 and the fixed coordinate
gap, the exact transverse test gives an explicit quadratic estimate. -/
theorem quadratic (gap t u x W : ℝ)
    (norm : W^2 = 1+x^2+t^2)
    (test : 1+gap*t ≤ W) (hg : 0 < gap) (ht : 0 ≤ t)
    (small : t ≤ gap) (roll : u ≤ 2*t) : gap*u ≤ 2*x^2 := by
  linarith only [norm, test, sq_nonneg (W-1), mul_le_mul_of_nonneg_left small ht,
    mul_le_mul_of_nonneg_left roll hg.le]

#print axioms companion
#print axioms end_section
#print axioms cosine
#print axioms steep
#print axioms unconditional
#print axioms planar
#print axioms pair
#print axioms height
#print axioms tangent
#print axioms quadratic

end OrourkeSofa.OrderedEdges

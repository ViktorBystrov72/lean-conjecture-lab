import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bounds for the two cubes at a diagonal pose

See TWO_CUBES.md. The density and slice integrals, the connected trace
argument and the reduction from opposite gate contacts are written proofs.
Here the variables in the scalar comparisons range over real intervals.
-/

namespace OrourkeSofa.TwoCubes

/-- Tail integral on the constant part of the square density. -/
theorem plateau (A : ℝ) (pos : 0 < A) :
    82/1000 < A/6 + (1/12+(208/1000)^2)/A - 208/1000 := by
  have h : (82/1000 + 208/1000 - A/6) < (1/12+(208/1000)^2)/A := by
    apply (lt_div_iff₀ pos).mpr
    linarith only [sq_nonneg (A-87/100)]
  linarith

/-- The other formula for the square tail. The denominator, without
the factor three, is the product of the two projection coefficients. -/
theorem slope (h : ℝ) (low : 1/2 ≤ h) (high : h ≤ 71/100) :
    246/1000*(2*h^2-1/2) < (h-208/1000)^3 := by
  have p : 0 ≤ (h-68/100)^2*(h+244/1000) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith only [p, high]

/-- Lower bound on the tail beyond 0.39, with a linear lower bound
on the second projection length for the more oblique directions. -/
theorem tail (a q : ℝ) (low : 577/1000 ≤ a) (high : a ≤ 92/100)
    (sign : 0 ≤ q) (norm : a^2+q^2=1) :
    2*a*(75/1000) < 235/1000*q + a/2 - 39/100 := by
  have p : 152/100 - 123/100*a ≤ q := by
    by_contra! h
    have g := mul_pos (sub_pos.mpr h) (show 0 < 152/100-123/100*a+q by linarith)
    linarith only [g, norm, high, mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high)]
  linarith only [low,p]

/-- Both tails of the centered slab together cost more than 3/80
when the two smaller components have combined length at least 1/5. -/
theorem centered (t : ℝ) (low : 5/100 ≤ t) (high : t ≤ 26/100) :
    3/80*(1/(4*t)-t) < 235/1000-t+8/10*t^2 := by
  have tp : 0 < t := by linarith
  have p : 0 ≤ (t-5/100)*(26/100-t)*(7145/10000-8/10*t) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high)) (by linarith)
  apply lt_of_mul_lt_mul_left _ tp.le
  have id : t * (1 / (4*t)) = 1/4 := by
    rw [← mul_div_assoc, mul_one]
    apply (div_eq_iff (by linarith : 4*t ≠ 0)).mpr
    ring
  linarith only [low, p, id]

/-- Exclusion of a slab normal close to the common cube axis.
Here b bounds the norm of d-n and c is the absolute cosine. -/
theorem axis (b c : ℝ) (distance : b^2 ≤ (35/10)^2-1)
    (cosine : 96/100 ≤ c^2) (sign : 0 ≤ c)
    (proj : c ≤ 22/100+b/5) : False := by
  have big : 97/100 ≤ c := by
    by_contra! h
    linarith only [cosine, mul_pos (sub_pos.mpr h) (show 0 < 97/100+c by linarith)]
  have lb : 37/10 < b := by linarith
  linarith only [distance, sq_nonneg (b-37/10),lb]

/-- In orthonormal diagonal coordinates the normalized lower gate
and its outer walls are between the two graphs of absolute value. -/
theorem gate (r H a : ℝ) :
    ((r+a-H ≤ 2*a ∧ 0 ≤ r+a+H) ∧ (0 ≤ r+a-H ∨ r+a+H ≤ 2*a)) ↔
      |H - abs r| ≤ a := by
  rw [abs_le]
  rcases le_total 0 r with h|h
  · rw [abs_of_nonneg h]
    constructor
    · rintro ⟨⟨l,_⟩,u|u⟩ <;> constructor <;> linarith
    · intro g
      exact ⟨⟨by linarith, by linarith⟩, Or.inl (by linarith)⟩
  · rw [abs_of_nonpos h]
    constructor
    · rintro ⟨⟨_,l⟩,u|u⟩ <;> constructor <;> linarith
    · intro g
      exact ⟨⟨by linarith, by linarith⟩, Or.inr (by linarith)⟩

/-- The larger of the two offsets is at least -0.0062. -/
theorem offset (R S p z l : ℝ) (order : S ≤ R) (len : 979/1000 ≤ l)
    (sum : l*(R+S)=p^2-p*z) (bound : z^2 ≤ (22/100)^2) :
    -(62/10000) ≤ R := by
  have pos : 0 < l := by linarith
  apply le_of_mul_le_mul_left _ pos
  linarith only [len, sum, bound, sq_nonneg (2*p-z), mul_le_mul_of_nonneg_left order pos.le]

/-- Integration of the triangular correction after extending the square
section to the entire real line. -/
theorem triangle :
    ((62/10000 + 2/10*(708/1000))^3 / (6/10) : ℝ) < 54/10000 := by
  norm_num

/-- Loss from the projection of the square, with the change in its
length and the change in the cutoff estimated simultaneously. -/
theorem projection (x l L a P E : ℝ) (low : 0 ≤ x)
    (len : 1+49/100*x ≤ L) (axisLen : 1-l ≤ 506/1000*x)
    (diag : a ≤ 708/1000) (p₀ : 0 ≤ P) (p₁ : P ≤ 6/10)
    (restrict : L*(82/1000)-P*(a-l/2-208/1000*L) ≤ E) :
    82/1000-51/1000*x ≤ E := by
  have h : a-l/2-208/1000*L ≤ (253/1000-208/1000*49/100)*x := by
    linarith
  linarith only [mul_le_mul_of_nonneg_left h p₀, mul_le_mul_of_nonneg_right p₁ low,
    len, restrict, low]

/-- After correction and division by the projected axis length,
a single cube costs more than the budget for the pair. -/
theorem loss (x l E : ℝ) (high : x ≤ 4/100) (len : l ≤ 1-x/2)
    (pos : 0 < l) (bound : 82/1000-51/1000*x ≤ E) :
    75/1000 < (E-54/10000)/l := by
  apply (lt_div_iff₀ pos).mpr
  linarith

#print axioms plateau
#print axioms slope
#print axioms tail
#print axioms centered
#print axioms axis
#print axioms gate
#print axioms offset
#print axioms triangle
#print axioms projection
#print axioms loss

end OrourkeSofa.TwoCubes

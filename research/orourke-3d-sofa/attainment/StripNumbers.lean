import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical and order estimates for replacing a strip of slab normals

See MATERIAL_STRIPS.md, AVERAGED_CUTS.md, OPEN_BOTTOM.md and
SMOOTH_CROSSINGS.md. All exponents in this file are rational.
-/

namespace OrourkeSofa.StripNumbers

/-- Both supports in the connection agree with the old ones on allowed
normals. If the upper side loses a point of excess z, the pair of this
point with a lower maximizer violates the width. -/
theorem allocation (x y f : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hf : 0 ≤ f) :
    let a := min x (max (f-y) (f/2))
    let b := min y (max (f-x) (f/2))
    0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ f ∧
    (x+y ≤ f → a = x ∧ b = y) ∧
    (∀ z ≤ x, a < z → f/2 < z ∧ f < z+y) := by
  dsimp
  refine ⟨le_min hx (le_max_of_le_right (by linarith)),
    le_min hy (le_max_of_le_right (by linarith)), ?_, ?_, ?_⟩
  · have ax := min_le_left x (max (f-y) (f/2))
    have by' := min_le_left y (max (f-x) (f/2))
    rcases le_total (f-y) (f/2) with ty|ty
    · rw [max_eq_right ty] at *
      have h := min_le_right x (f/2)
      rcases le_total (f-x) (f/2) with tx|tx
      · rw [max_eq_right tx]
        linarith only [h, min_le_right y (f/2)]
      · rw [max_eq_left tx]
        linarith only [ax, min_le_right y (f-x)]
    · rw [max_eq_left ty]
      linarith only [by', min_le_right x (f-y)]
  · intro h
    exact ⟨min_eq_left (le_max_of_le_left (by linarith)),
      min_eq_left (le_max_of_le_left (by linarith))⟩
  · intro z hz lt
    have h := (min_lt_iff.mp lt).resolve_left (not_lt.mpr hz)
    obtain ⟨a,b⟩ := max_lt_iff.mp h
    exact ⟨b,by linarith⟩

/-- The diagonal can give a positive depth after the off-diagonal
planes are erased. Its optimized bound is quadratic in B. -/
theorem diagonal (D B C q c : ℝ) (hc : 0 < c)
    (bound : D + c*q^2 ≤ C*B*|q|) : 4*c*D ≤ C^2*B^2 := by
  have h := sq_nonneg (2*c*|q|-C*B)
  rw [sub_sq, mul_pow, sq_abs] at h
  nlinarith only [h, mul_le_mul_of_nonneg_left bound hc.le]

/-- Budget for the horizontal translation in (10). Here ε > 0,
j is the derivative scale, D is the old depth and d the retained one. -/
theorem horizontal (ε j D d m P Q L : ℝ)
    (p : P ≤ ε*j^2/4) (q : Q ≤ ε*j^2/8) (l : L ≤ ε*j^2/8)
    (step : D + ε*j^2 - P - Q - L ≤ m)
    (retained : d ≤ D) : ε*j^2/2 ≤ m - d := by
  linarith

/-- The exponents for the sharpened gain bound with the diagonal retained. -/
theorem gain_powers :
    let H : ℚ := 31/20
    let a : ℚ := 151/40
    let L : ℚ := 3/2
    L < H ∧ 2 < a-H ∧ 1+a-H/2 = 4 ∧ a < 4 ∧
    a/2 < H+1/2 ∧ L < 1+H/2 ∧ L+4 < a+2 ∧
    2 < 2*H ∧ a+2 < 4+a/2 ∧ 4+a/2 = 471/80 ∧
    1/10 < 6-(4+a/2) := by
  norm_num

/-- The support at the new endpoint controls the sum, so a lower bound
on p controls both nonnegative transverse coordinates. -/
theorem transverse (p b e k δ l c : ℝ)
    (bp : 0 ≤ b) (ep : 0 ≤ e) (cp : 0 ≤ c) (cs : c ≤ 1)
    (lower : c*b-k*l ≤ p) (upper : p+e ≤ k*δ)
    (lpos : 0 ≤ k*l) (dpos : 0 ≤ k*δ) :
    c*(b+e) ≤ k*(δ+l) ∧ |p| ≤ k*(δ+l) ∧ e ≤ k*(δ+l) := by
  have h := mul_nonneg cp bp
  have g := mul_le_mul_of_nonneg_right cs ep
  exact ⟨by linarith,abs_le.mpr ⟨by linarith,by linarith⟩,by linarith⟩

/-- Combine the two bounds at δ = l. The constant k can be enlarged
once to cover both estimates. -/
theorem merge (e δ l k : ℝ) (le : 0 ≤ e) (ll : 0 < l) (lk : 0 ≤ k)
    (cost : δ*e ≤ k*l^2) (near : e ≤ k*(δ+l)) : e ≤ 2*k*l := by
  rcases le_total δ l with lo|hi
  · linarith only [near, mul_le_mul_of_nonneg_left lo lk]
  · apply le_of_mul_le_mul_left _ ll
    linarith only [cost, mul_le_mul_of_nonneg_right hi le, mul_nonneg lk (sq_nonneg l)]

/-- A dyadic shell on the varying side, the box on the fixed side,
the gained box and the remaining length exponent, respectively. -/
theorem closing_powers (j : ℚ) :
    let l : ℚ := 3/2
    let cost := (1+l)/2+l+3
    let gain := l+2+3
    j+(3-j)+3 = 6 ∧ 2*l+3 = 6 ∧
    cost = 23/4 ∧ gain = 13/2 ∧ cost < 6 ∧
    1 + cost - gain = 1/4 := by
  dsimp
  exact ⟨by ring, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

#print axioms allocation
#print axioms diagonal
#print axioms horizontal
#print axioms gain_powers
#print axioms transverse
#print axioms merge
#print axioms closing_powers

end OrourkeSofa.StripNumbers

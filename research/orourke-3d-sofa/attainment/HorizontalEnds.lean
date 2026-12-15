import SwitchTorque
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Horizontal contact lines and the two ends

The rectangle estimate and the definition of the stopping levels are
geometric inputs from HORIZONTAL_ENDS.md. The finite sum below permits
arbitrary gaps in the list of occupied dyadic scales.
-/

namespace OrourkeSofa.HorizontalEnds

/-- Comparing the new maximizer to a fixed top witness. The error
includes all terms other than the change in abscissa and height. -/
theorem select_top (a x y X H E : ℝ) (ha : 0 < a) (top : y ≤ H)
    (comparison : H-a*X ≤ y-a*x+a*E) : x ≤ X+E := by
  apply le_of_mul_le_mul_left _ ha
  linarith only [top,comparison]

/-- The preliminary change decreases a height difference in either sign.
Here D is the signed original tilt and R the signed rate. -/
theorem height (weight D R : ℝ) (move : 0 < weight) (tilt : 0 < D) (rate : 0 < R) :
    -weight*D*R < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr move) tilt) rate

/-- On a crossing rectangle the allowed budget would have to be at
least a fixed positive multiple of the cube of its horizontal scale. -/
theorem crossing (r D c : ℝ) (hr : 0 < r) (area : c*r^4 ≤ D*r) : c*r^3 ≤ D := by
  apply le_of_mul_le_mul_right _ hr
  linarith only [area]

/-- The rectangle of width proportional to S*w produces this cubic
inequality, with the area estimate already squared. -/
theorem short (S w D : ℝ) (hw : 0 < w) (area : S*(S*w^2)^2 ≤ D*w) :
    (S*w)^3 ≤ D := by
  apply le_of_mul_le_mul_right _ hw
  linarith only [area]

def reserve (F U h q : ℝ) : ℝ := (12*F-2*q)*(h+U)

/-- q = n/S is bounded by F on the sampled scales. -/
theorem last (F U h q : ℝ) (p : 0 < U) (a : U ≤ h) (b : 0 ≤ q) (c : q ≤ F) :
    h*q ≤ reserve F U h q := by
  unfold reserve
  have hp := p.trans_le a
  linarith only [mul_nonneg (sub_nonneg.mpr c) hp.le, mul_nonneg (sub_nonneg.mpr c) p.le,
    mul_nonneg hp.le b,mul_nonneg p.le b]

/-- When the next (smaller) scale stops past the current scale,
the two stops and right derivatives coincide and q at least doubles.
Otherwise the sum of the stop and the scale decreases by a fixed factor. -/
theorem step (F U h q V g z : ℝ) (p : 0 < U) (a : U ≤ h) (b : 0 ≤ q) (c : q ≤ F)
    (v : 0 < V) (d : V ≤ g) (e : 0 ≤ z) (gap : 2*V ≤ U)
    (rule : g ≤ U ∨ (g = h ∧ 2*q ≤ z)) :
    h*q + reserve F V g z ≤ reserve F U h q := by
  unfold reserve
  have hp := p.trans_le a
  have gp := v.trans_le d
  have f := b.trans c
  rcases rule with small | ⟨rfl,twice⟩
  · have drop : 4*(g+V) ≤ 3*(h+U) := by linarith only [a,gap,small]
    linarith only [mul_le_mul_of_nonneg_left drop f, mul_nonneg e (add_nonneg gp.le v.le),
      mul_le_mul_of_nonneg_right c hp.le, mul_le_mul_of_nonneg_right c p.le, mul_nonneg p.le f]
  · have uv : 0 ≤ U-V := by linarith only [v,gap]
    linarith only [mul_nonneg (show 0 ≤ 12*F-2*q by linarith only [b,c]) uv,
      mul_le_mul_of_nonneg_right twice (add_nonneg hp.le v.le),mul_nonneg b hp.le,
      mul_nonneg b v.le]

/-- Uniform finite partial sums. The last index is included. -/
theorem stopped_sum (F : ℝ) (U h q : ℕ → ℝ) (k : ℕ)
    (data : ∀ j ≤ k, 0 < U j ∧ U j ≤ h j ∧ 0 ≤ q j ∧ q j ≤ F)
    (gaps : ∀ j < k, 2*U (j+1) ≤ U j)
    (stops : ∀ j < k, h (j+1) ≤ U j ∨ (h (j+1) = h j ∧ 2*q j ≤ q (j+1))) :
    ∑ j ∈ Finset.range (k+1), h j*q j ≤ 12*F*(h 0+U 0) := by
  have chain (i : ℕ) (hi : i ≤ k) :
      (∑ j ∈ Finset.range i, h j*q j) + reserve F (U i) (h i) (q i) ≤
        reserve F (U 0) (h 0) (q 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have lt : i < k := hi
      obtain ⟨p,a,b,c⟩ := data i lt.le
      obtain ⟨v,d,e,_⟩ := data (i+1) hi
      rw [Finset.sum_range_succ,add_assoc]
      exact le_trans (add_le_add_right (step _ _ _ _ _ _ _ p a b c v d e (gaps i lt)
        (stops i lt)) _) (ih lt.le)
  obtain ⟨p,a,b,c⟩ := data k le_rfl
  obtain ⟨p₀,a₀,b₀,_⟩ := data 0 (Nat.zero_le _)
  rw [Finset.sum_range_succ]
  refine le_trans (add_le_add_right (last _ _ _ _ p a b c) _) ?_
  refine le_trans (chain k le_rfl) ?_
  unfold reserve
  exact mul_le_mul_of_nonneg_right (by linarith only [b₀]) (add_nonneg (p₀.le.trans a₀) p₀.le)

#print axioms select_top
#print axioms height
#print axioms crossing
#print axioms short
#print axioms last
#print axioms step
#print axioms stopped_sum

end OrourkeSofa.HorizontalEnds

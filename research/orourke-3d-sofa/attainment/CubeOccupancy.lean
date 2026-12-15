import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A second loss at the diagonal

Scalar implications of CUBE_OCCUPANCY.md. The two projection estimates
and the passage to the diagonal are geometric inputs.
-/

namespace OrourkeSofa.CubeOccupancy

/-- Center offsets in the direction nearly parallel to the common axis. -/
theorem offset (t s a b d e : ℝ)
    (da : 0 ≤ d) (db : 0 ≤ e) (ua : a ≤ 1) (ub : b ≤ 1)
    (la : 97/100 < a) (lb : 97/100 < b) (budget : d+e < 86/1000)
    (first : t ≤ a*d+(1-a)/2) (second : s ≤ b*e+(1-b)/2) :
    t+s < 116/1000 := by
  linarith only [first,second,la,lb,budget,
    mul_le_mul_of_nonneg_right ua da, mul_le_mul_of_nonneg_right ub db]

/-- Lower bound for the larger radial offset, by completing a square. -/
theorem radial (p z L R S : ℝ) (h : 0 < L) (hR : S ≤ R)
    (sum : (R+S)*L = p^2-p*z) : -(z^2) ≤ 8*L*R := by
  linarith only [sum,mul_le_mul_of_nonneg_right hR h.le,sq_nonneg (2*p-z)]

/-- Each row uses the symmetric bound on the positive terms and
a bound on the triangular correction. -/
theorem budgets (a b : ℝ) (budget : a+b < 86/1000)
    (first : 82/1000-52/1000*(24/100:ℝ)^2 -
      (75/10000+24/100*708/1000)^3/(3*(24/100)) ≤ a)
    (second : b < 15/1000 → 82/1000-52/1000*(7/100:ℝ)^2 -
      (24/10000+7/100*708/1000)^3/(3*(7/100)) ≤ a) :
    b < 5/1000 := by
  have h : b < 15/1000 := by linarith only [first,budget]
  linarith only [second h,budget]

/-- A lower offset of the second center would put the first cube
outside the strong convexity bound for the two positive terms. -/
theorem height (R H K L a : ℝ) (large : 9996/10000 < L)
    (close : H-K < 215/1000) (budget : a < 86/1000)
    (extra : H ≤ R+L/2-95/1000 →
      82/1000-52/1000*(25/1000:ℝ)^2+79/100*(95/1000:ℝ)^2-11/100000 ≤ a) :
    R+189/1000 < K := by
  by_contra! h
  have h' : H ≤ R+L/2-95/1000 := by linarith only [h,close,large]
  linarith only [extra h', budget]

/-- The entire short axial interval in the second cube lies too high
on the specified tail of its transverse coordinate. -/
theorem tail (R K L s h pv delta : ℝ)
    (big : 21/100 < R) (high : R+189/1000 < K)
    (lower : 9996/10000 < L) (upper : L ≤ 1)
    (left : 13/100 ≤ s) (right : s ≤ 29/100)
    (tip : 413/1000 < h)
    (tilt : |pv| ≤ (25/1000)*(708/1000))
    (sum : |delta| ≤ 4/1000) :
    |-R+delta+pv+L*s| + 708/1000 < K+h := by
  obtain ⟨t₁,t₂⟩ := abs_le.mp tilt
  obtain ⟨d₁,d₂⟩ := abs_le.mp sum
  have pos : 0 ≤ s := by linarith only [left]
  rw [← lt_sub_iff_add_lt, abs_lt]
  constructor
  · linarith only [high,tip,t₁,d₁,left,mul_le_mul_of_nonneg_right lower.le pos]
  · linarith only [high,tip,t₂,d₂,big,right,mul_le_mul_of_nonneg_right upper pos]

/-- A lower bound uniform in the two components of the square projection
on the sloping part of its density. -/
theorem sloping (b t : ℝ) (hb : 0 < 4*b^2-1) :
    1/4-t^2 ≤ (b-t)^2/(4*b^2-1) := by
  rw [le_div_iff₀ hb]
  linarith only [sq_nonneg (2*b*t-1/2)]

/-- The two possible ranges of the first offset both contradict the budget. -/
theorem second_loss (R b : ℝ) (small : b < 5/1000)
    (near : R ≤ 21/100 → 82/1000-52/1000*(25/1000:ℝ)^2 -
        1416/1000*(214/1000+25/1000*708/1000:ℝ)^2 ≤ b)
    (far : 21/100 < R → 16/100*(5/100:ℝ) ≤ b) : False := by
  rcases le_or_gt R (21/100) with h | h
  · linarith only [small, near h]
  · linarith only [small, far h]

/-- Outside the set where both alternatives hold, one companion
is required on each half. Inside, the signed axial coordinate is small. -/
theorem halves (c p r t : ℝ) (hc : 0 < c) (hp : 0 < p)
    (plus : c*r-p*t ≤ 1) (minus : -c*r-p*t ≤ 1) :
    c*|r| ≤ 1+p*t ∧ ((c*r-p*t ≥ 0 ∧ -c*r-p*t ≥ 0) ↔
      (t ≤ 0 ∧ c*|r| ≤ -p*t)) := by
  have H : c*|r| = |c*r| := by rw [abs_mul, abs_of_pos hc]
  rw [H,abs_le,abs_le]
  refine ⟨⟨?_,?_⟩, ?_⟩
  · linarith only [minus]
  · linarith only [plus]
  constructor
  · rintro ⟨a,b⟩
    have hn : t ≤ 0 := by
      apply le_of_mul_le_mul_left _ hp
      linarith only [a,b]
    exact ⟨hn,by linarith only [a],by linarith only [b]⟩
  · rintro ⟨_,a,b⟩
    constructor <;> linarith only [a,b]

#print axioms offset
#print axioms radial
#print axioms budgets
#print axioms height
#print axioms tail
#print axioms sloping
#print axioms second_loss
#print axioms halves

end OrourkeSofa.CubeOccupancy

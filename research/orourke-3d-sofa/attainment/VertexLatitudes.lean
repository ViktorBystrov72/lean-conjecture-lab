import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar estimates for first activation of a section at a fixed vertex

These calculations concern VERTEX_LATITUDES.md. The paired area law,
the maximal function estimate and the summability argument are geometric
and measure-theoretic steps in the note.
-/

namespace OrourkeSofa.VertexLatitudes

/-- Quadratic comparison with an allowed slope using the two means. -/
theorem compare (C G C' G' e p q Fx Fy D Y c K t : ℝ)
    (atLabel : C = G - e)
    (support : C + (Fx-D)*p + (Fy-Y)*q ≤ C')
    (allowed : C' ≤ G')
    (curvature : G' ≤ G + Fx*p + Fy*q - c*t^2*p^2 + K*q^2) :
    c*t^2*p^2 - D*p - Y*q ≤ e + K*q^2 := by
  linarith only [atLabel,support,allowed,curvature]

/-- With a positive vertical mean and zero horizontal offset, the
height is a strict local minimum on the allowed set. -/
theorem first_minimum (p q Y c K t : ℝ) (hc : 0 < c)
    (ht : 0 < t) (small : -(K*q) < Y) (below : q ≤ 0)
    (bound : c*t^2*p^2 - Y*q ≤ K*q^2) : p = 0 ∧ q = 0 := by
  have pos := mul_pos hc (pow_pos ht 2)
  have eq : q = 0 := by
    rcases below.eq_or_lt with h | h
    · exact h
    · linarith only [bound, mul_lt_mul_of_neg_right small h,
        mul_nonneg pos.le (sq_nonneg p)]
  refine ⟨?_,eq⟩
  subst q
  by_contra hp
  linarith only [bound, mul_pos pos (sq_pos_of_ne_zero hp)]

/-- Compare the section maximum at t with the one at four times
the scale and keep the nonnegative baseline. -/
theorem full_face (h t F0 F F' Y r : ℝ) (ht : t ≤ 2*h) (hy : 0 ≤ Y)
    (base : F0 ≤ F) (test : F + (4*h-t)*Y ≤ F')
    (high : F'-F0 ≤ r) : 2*h*Y ≤ r := by
  linarith only [base,test,high,mul_le_mul_of_nonneg_right ht hy]

/-- Separation within a height bin. Use p with its sign reversed
when the other endpoint is taken first. -/
theorem bin (p D h n K : ℝ) (hp : 0 ≤ p) (hh : 0 < h) (hn : 0 < n)
    (large : h^3 * n^3 ≤ D) (bound : D * p ≤ K * h^4 * n^2) :
    n * p ≤ K * h := by
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos hh 3) (pow_pos hn 2))
  linarith only [mul_le_mul_of_nonneg_right large hp, bound]

/-- Complete a square in the angular estimate. -/
theorem absorb (a b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (bound : a^2 ≤ a*b + c^2) : a ≤ b+c := by
  by_contra! h
  have pos : 0 < a := (add_nonneg hb hc).trans_lt h
  have lt : c < a := (le_add_of_nonneg_left hb).trans_lt h
  linarith only [bound, mul_lt_mul_of_pos_right h pos,
    mul_le_mul_of_nonneg_right lt.le hc]

/-- Dot product with the chord joining the ideal mean to a second
point of the circular arc. Here d is the cosine of the longitude gap. -/
theorem same_latitude (u v d : ℝ) (unit : u^2+v^2 = 1) :
    u*((u-1)*d+1)+v^2 = 1+u*(1-u)*(1-d) := by
  linarith only [unit]

/-- The vertical component of the error in the reflected mean. -/
theorem vertical_error (x t X X0 Y Z Z0 D D0 : ℝ)
    (atLabel : Z+x*X+t*Y = D) (atArc : Z0+x*X0 = D0) :
    Z-Z0 = D-D0-x*(X-X0)-t*Y := by
  linarith only [atLabel,atArc]

#print axioms compare
#print axioms first_minimum
#print axioms full_face
#print axioms bin
#print axioms absorb
#print axioms same_latitude
#print axioms vertical_error

end OrourkeSofa.VertexLatitudes

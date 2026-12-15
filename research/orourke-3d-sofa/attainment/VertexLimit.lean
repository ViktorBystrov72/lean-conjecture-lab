import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounds for the limiting area on a rescaled layer

These are the scalar parts of VERTEX_LIMIT.md, including the one-sided
change of the tilt, two envelope comparisons and the use of the two
extreme heights to bound the projected area of a short interval.
-/

namespace OrourkeSofa.VertexLimit

/-- The decrease of the vertical coefficient bounds the ordinate of any
possible loss, for both signs of the horizontal change. -/
theorem downward (u s r x y v m B K L G G' : ℝ)
    (hm : 0 < m) (xbound : v*x ≤ m*(K*y)) (hy : 0 ≤ y)
    (drift : K+1 ≤ B) (old : u+s*x+r*y ≤ G)
    (lost : G' < u+(s+v)*x+(r-B*m)*y) (cost : G-G' ≤ L*m) : y < L := by
  apply lt_of_mul_lt_mul_left _ hm.le
  linarith only [old,lost,cost,xbound,
    mul_le_mul_of_nonneg_right drift (mul_nonneg hm.le hy)]

/-- Gap from the old roof to the competitor, and error after the change. -/
theorem envelope (F p q a b : ℝ) (active : F = q) (old : p ≤ F)
    (winner : q+a ≤ p+b) :
    0 ≤ F-p ∧ F-p ≤ b-a ∧ 0 ≤ p+b-F-a ∧ p+b-F-a ≤ b-a := by
  constructor
  · linarith only [old]
  refine ⟨?_,?_,?_⟩ <;> linarith only [active,old,winner]

/-- The same step along a signed coordinate pays for a small change
of maximizing slope as for a large one. -/
theorem steps (F F' q p v D e cost : ℝ) (he : 0 < e)
    (near : cost ≤ e*D) (far : cost ≤ e) (dir : D/2 ≤ p-q)
    (support : F + 4*e*p-cost ≤ F') (secant : F' ≤ F+4*e*v) :
    q+D/4 ≤ v ∧ p-1/4 ≤ v := by
  constructor
  · apply le_of_mul_le_mul_left _ he
    linarith only [near, support, secant, mul_le_mul_of_nonneg_left dir he.le]
  · apply le_of_mul_le_mul_left _ he
    linarith only [far, support, secant]

/-- One downward change for each sign recovers a signed horizontal test. -/
theorem two_signs (e L a b M : ℝ) (he : 0 < e)
    (vertical : -(L*e) ≤ b)
    (plus : e*(a+b) ≤ M*e^2) (minus : e*(-a+b) ≤ M*e^2) :
    |a| ≤ (L+M)*e := by
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ he <;>
    linarith only [plus,minus,mul_le_mul_of_nonneg_left vertical he.le]

/-- A one-sided bound suffices for a centered variable after integration. -/
theorem absolute (x A : ℝ) (h : x ≤ A) (ha : 0 ≤ A) : |x| ≤ 2*A-x := by
  rw [abs_le]
  constructor <;> linarith only [h,ha]

/-- Two centered projections to the end labels bound the first absolute
moment of the projection to the entire secant. -/
theorem secant (p q m A C D l : ℝ) (hl : 0 < l) (hd : l ≤ D)
    (hm : 0 ≤ m) (left : p ≤ 2*A*l^2) (right : q ≤ 2*A*l^2)
    (triangle : D*m ≤ p+q+C*l^2) : m ≤ (4*A+C)*l := by
  apply le_of_mul_le_mul_left _ hl
  linarith only [left,right,triangle,mul_le_mul_of_nonneg_right hd hm]

#print axioms downward
#print axioms envelope
#print axioms steps
#print axioms two_signs
#print axioms absolute
#print axioms secant

end OrourkeSofa.VertexLimit

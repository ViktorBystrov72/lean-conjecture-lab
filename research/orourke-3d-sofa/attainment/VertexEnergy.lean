import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Scalar identities for the rescaled graph at a stationary contact

See VERTEX_ENERGY.md for the area and compactness arguments.
-/

namespace OrourkeSofa.VertexEnergy

/-- Dimensionless height and its logarithmic derivative on an active
plane. Here u=t/Y, c=C/Y^2 and err=2wc-u^2. -/
theorem graph (s x w c u err g v : ℝ)
    (value : g=s*x+u-c) (rate : v=2*c-u) (cost : 2*w*c=u^2+err) :
    2*w*(s*x+w/2-g) = (u-w)^2 + err ∧
    w*v = u*(u-w)+err := by
  rw [value, rate]
  constructor <;> linarith only [cost]

/-- Exact factor of the square in the centered flux, after
clearing positive powers of the heights. -/
theorem flux (a b t : ℝ) :
    t*(a-b)*(a^5-b^5) =
      t*(a-b)^2*(a^4+a^3*b+a^2*b^2+a*b^3+b^4) := by
  ring

theorem weight (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a^4 ≤ a^4+a^3*b+a^2*b^2+a*b^3+b^4 := by
  linarith only [show 0 ≤ a^3*b+a^2*b^2+a*b^3+b^4 by positivity]

/-- For a nonpositive tilt the rate of (4) is controlled by
the change under multiplication of 1/Y by k. -/
theorem rate (d c k : ℝ) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hk : 0 ≤ k) (one : k ≤ 1) :
    (1-k)*(d+2*c) ≤ 2*((d+c)-(k*d+k^2*c)) := by
  linarith only [mul_nonneg (sub_nonneg.mpr one) hd,
    mul_nonneg (mul_nonneg hk (sub_nonneg.mpr one)) hc]

/-- Strict separation of the two derivatives at the intersection.
A and B denote the two values of sqrt(1+s^2). -/
theorem slopes (p q A B r : ℝ) (order : p < q)
    (a : 0 < A) (b : 0 < B) (aa : A^2 = 1+p^2) (bb : B^2 = 1+q^2)
    (cross : p*r + A/2 = q*r + B/2) :
    2*A*r+p < 0 ∧ 0 < 2*B*r+q := by
  have prod : (A*B)^2 = (1+p*q)^2+(p-q)^2 := by
    rw [mul_pow, aa, bb]
    ring
  have strict : 1+p*q < A*B := by
    by_contra! h
    have bound := pow_le_pow_left₀ (mul_pos a b).le h 2
    linarith only [bound, prod, sq_pos_of_ne_zero (sub_ne_zero.mpr order.ne)]
  have pos := sub_pos.mpr order
  constructor
  · apply neg_of_mul_neg_left _ pos.le
    linarith only [congrArg (fun x => A*x) cross, aa, strict]
  · apply pos_of_mul_pos_left _ pos.le
    linarith only [congrArg (fun x => B*x) cross, bb, strict]

/-- Two distinct limits with different constant areas cannot have
the same accumulation value of the integral. For a fixed area a
single line has to satisfy a quadratic equation. -/
theorem triangle (s a b w Z : ℝ) (hw : w^2=1+s^2)
    (eq : 8*Z*(s-a)*(b-s)=w^2*((s-a)+(b-s))) :
    (8*Z+b-a)*s^2 - 8*Z*(a+b)*s + 8*Z*a*b+b-a = 0 := by
  have h := congrArg (fun x => x*(b-a)) hw
  linarith only [h, eq]

/-- The supporting height computed by maximizing a parabola. -/
theorem support (d t Y : ℝ) :
    4*d*(t*Y-d*Y^2) ≤ t^2 := by
  linarith only [sq_nonneg (2*d*Y-t)]

#print axioms graph
#print axioms flux
#print axioms weight
#print axioms rate
#print axioms slopes
#print axioms triangle
#print axioms support

end OrourkeSofa.VertexEnergy

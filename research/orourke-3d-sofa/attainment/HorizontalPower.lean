import SwitchTorque
import Mathlib.Tactic.Ring

/-!
# Estimates for the inverse heights of two horizontal rows

The geometric inputs are the packet and graph estimates in HORIZONTAL_POWER.md.
The scale induction uses a variable upper endpoint for the comparison bound.
-/

namespace OrourkeSofa.HorizontalPower

/-- Upper support in the unnormalized frame. X is measured from the
second inner line and Z is measured down from the plane z = 1. -/
theorem height (t d v e X Z Z₀ h : ℝ) (p : 0 ≤ 1+v*t) (endpt : 0 ≤ h)
    (top : (v*d+e)*Z₀ ≤ (t*e-d)*X-(1+v*t)*h+(v*d+e)*Z) :
    (d-t*e)*X ≤ (v*d+e)*(Z-Z₀) := by
  linarith only [top,mul_nonneg p endpt]

/-- Keep the first projection signed. The large term containing t*Z
cancels before bounding any of the coordinates by their absolute values. -/
theorem cancellation (t d v e X Z Z₀ Q W Y : ℝ) (perp : v=t+e*d)
    (top : (d-t*e)*X ≤ (v*d+e)*(Z-Z₀)) :
    (d-t*e)*(X-Q+d*Y-t*Z+t*W) ≤
      (d-t*e)*(-Q+d*Y-t*Z₀+t*W)+e*(1+d^2+t^2)*(Z-Z₀) := by
  subst v
  linarith only [top]

/-- Integrated weight of the large-Z and small-Z parts of the end. -/
theorem split (T near far total m moment : ℝ) (ht : 0 < T)
    (sum : total=near+far) (box : near ≤ m) (high : T*far ≤ moment)
    (weight : moment ≤ T*m) : total ≤ 2*m := by
  have le := le_of_mul_le_mul_left (high.trans weight) ht
  linarith only [sum,box,le]

/-- M includes the fixed constant in the bounds for both upper integrals. -/
theorem projection (T n M X U Z : ℝ) (ht : 0 < T) (hn : 0 ≤ n)
    (main : T*X ≤ (T^2+n)*Z+T*(T^2+n)*U) (mass : U ≤ M) (first : Z ≤ T*M) :
    X ≤ 2*(T^2+n)*M := by
  have a := add_nonneg (sq_nonneg T) hn
  apply le_of_mul_le_mul_left _ ht
  linarith only [main,mul_le_mul_of_nonneg_left first a,
    mul_le_mul_of_nonneg_left mass (mul_nonneg ht.le a)]

/-- A distant positive tilt cannot be active on the sampling rectangle. -/
theorem rectangle (c s B A R : ℝ) (hc : 0 < c) (hs : 0 < s) (hb : 0 < B)
    (test : c*s^2*B/2 ≤ A*B+R*B) (ax : A ≤ c*s^2/8) (width : R ≤ c*s^2/8) :
    False := by
  linarith only [test,mul_le_mul_of_nonneg_right ax hb.le,
    mul_le_mul_of_nonneg_right width hb.le,mul_pos (mul_pos hc (pow_pos hs 2)) hb]

/-- Divide the crossing estimate by T before making the two absorptions. -/
theorem crossing (a r b u v : ℝ) (hr : 0 ≤ r)
    (test : a*r ≤ b+u*r+v*r) (small : u ≤ a/4) (scale : v ≤ a/4) :
    a*r ≤ 2*b := by
  linarith only [test,mul_le_mul_of_nonneg_right small hr,mul_le_mul_of_nonneg_right scale hr]

/-- The error proportional to the square of the height can be absorbed. -/
theorem area (c T B K m : ℝ) (ht : 0 < T)
    (count : c*T*B^2 ≤ K*(T^2+T*B^2)*m) (small : K*m ≤ c/2) :
    c*B^2 ≤ 2*K*T*m := by
  apply le_of_mul_le_mul_left _ ht
  linarith only [count,mul_le_mul_of_nonneg_right small (mul_nonneg ht.le (sq_nonneg B))]

/-- The powers for L and the inverse modulus, with r = sqrt 2. -/
theorem exponents (r x q : ℝ) (hr : r^2=2) (hx : x=r-1) (hq : 2*q=r) :
    x*(1+q)=q ∧ 2*q=1+x := by
  subst x
  rw [show q=r/2 by linarith only [hq]]
  constructor <;> linarith only [hr]

/-- P and D denote the already scaled factors P^q and eta^q. -/
theorem step (A D P L B K : ℝ) (ap : 0 ≤ A) (dp : 0 ≤ D) (pp : 0 ≤ P)
    (old : L ≤ A*P) (large : K ≤ A*D^2)
    (cases : B ≤ D*L/2 ∨ B^2 ≤ K*A*P^2) : B ≤ A*(D*P) := by
  rcases cases with short | area_bound
  · linarith only [short,mul_le_mul_of_nonneg_left old dp,mul_nonneg ap (mul_nonneg dp pp)]
  · by_contra! bad
    have rhs := mul_nonneg ap (mul_nonneg dp pp)
    linarith only [area_bound,mul_le_mul_of_nonneg_right large (mul_nonneg ap (sq_nonneg P)),
      mul_pos (sub_pos.mpr bad) (add_pos_of_pos_of_nonneg (rhs.trans_lt bad) rhs)]

#print axioms height
#print axioms cancellation
#print axioms split
#print axioms projection
#print axioms rectangle
#print axioms crossing
#print axioms area
#print axioms exponents
#print axioms step

end OrourkeSofa.HorizontalPower

import SwitchTorque
import Mathlib.Tactic.Ring

/-!
# Positive tilt at the bottom corner

Scalar steps of HORIZONTAL_EXCLUSION.md. The inputs include the
one-sided support probe, the box and graph area laws, and the
integral comparison from the partial-row change.
-/

namespace OrourkeSofa.HorizontalExclusion

/-- The full inner wall at a material corner and an inner equality. -/
theorem corner (x v d y Y Δ : ℝ) (atCorner : d*Y ≤ Δ)
    (atInner : x + v + d*y = d*Y - Δ) : x + d*y ≤ -v := by
  linarith only [atCorner,atInner]

/-- Here v = t q. Only the probe farther out on the same sign is needed. -/
theorem probe (x v d y ξ R : ℝ) (px : 0 ≤ x) (pd : 0 ≤ d) (py : 0 ≤ y)
    (balance : x+d*y ≤ -v) (far : -R ≤ x+(1+ξ)*v) :
    0 ≤ -v ∧ ξ*(-v) ≤ R ∧ x ≤ -v ∧ d*y ≤ -v := by
  have a := mul_nonneg pd py
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [balance,far,px,a]

/-- After absorbing fixed constants, the three box dimensions are
P ρ, H, ρ where ρ = P H and H tends to zero. -/
theorem box (P ρ H : ℝ) (hp : 0 ≤ P) (small : P ≤ 1)
    (hh : 0 ≤ H) (scale : ρ = P*H) :
    (P*ρ)*H + H*ρ + ρ*(P*ρ) ≤ 3*H*ρ := by
  have hr : 0 ≤ ρ := scale.symm ▸ mul_nonneg hp hh
  have a : P*ρ ≤ ρ := by linarith only [mul_le_mul_of_nonneg_right small hr]
  have b : ρ ≤ H := by linarith only [scale,mul_le_mul_of_nonneg_right small hh]
  linarith only [mul_le_mul_of_nonneg_right a hh,mul_le_mul_of_nonneg_left (a.trans b) hr]

/-- For a gate endpoint y ≥ 1/2 already gives a fixed gap above the
tilt allowed by a full row. R accounts for both support errors. -/
theorem partial_gap (x v d y Y Δ t R : ℝ) (pd : 0 ≤ d) (high : 1/2 ≤ y)
    (atInner : x+v+d*y = d*Y-Δ) (margin : t^2/2-Δ ≤ R)
    (probeBound : -R ≤ x+v) (small : 8*R ≤ d) :
    t^2/2+d/4 ≤ Y*d := by
  linarith only [atInner,margin,probeBound,small,mul_le_mul_of_nonneg_left high pd]

/-- The full wall has at most the quadratic tilt, with the quartic
correction D^2 / 2 kept explicit. -/
theorem full_bound (s D Y w A : ℝ) (norm : w^2 = 1+s^2+D^2)
    (outer : 0 ≤ A) (inner : D*Y ≤ w-1-A) : Y*D ≤ s^2/2+D^2/2 := by
  linarith only [norm,outer,inner,sq_nonneg (w-1)]

/-- Scaled separation, valid also on flat faces. -/
theorem separate (u v d D Y c : ℝ)
    (old : u^2/2+c ≤ Y*d) (new : Y*D ≤ v^2/2+c/4)
    (near : |v-u| * |v+u| ≤ c/2) : c/2 ≤ Y*(d-D) := by
  rw [← abs_mul] at near
  linarith only [old,new,(abs_le.mp near).2]

/-- Both section estimates use the same cost scale Pr times area rL. -/
theorem scale (P L r : ℝ) (link : r = P*L) :
    P*r*(r*L) = r^3 ∧ (L*P+r)*r^3 = 2*P^2*(r*L)^2 := by
  subst r
  constructor <;> ring

/-- After dividing by strip area and volume scales, negligible box
weight and small cost cannot account for the whole strip. -/
theorem incompatible (a b c E : ℝ) (cover : 1 ≤ a+b+c)
    (cornerBound : a ≤ 1/4) (horizontal : b^2 ≤ E)
    (vertical : c^2 ≤ E) (small : E ≤ 1/16) : False := by
  linarith only [cover,cornerBound,horizontal,vertical,small,
    sq_nonneg (b-1/4),sq_nonneg (c-1/4)]

#print axioms corner
#print axioms probe
#print axioms box
#print axioms partial_gap
#print axioms full_bound
#print axioms separate
#print axioms scale
#print axioms incompatible

end OrourkeSofa.HorizontalExclusion

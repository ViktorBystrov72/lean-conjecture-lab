import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Scalar steps in the horizontal section argument

The functions, probability measures and geometric hypotheses are in VALLEY_FLUX.md.
-/

namespace OrourkeSofa.ValleyFlux

theorem support (n z H t Y f : ℝ) (sep : f < Y)
    (atCurve : H ≤ z - t*(Y-f))
    (atPoint : z ≤ H - n*(f-Y)) : t ≤ n := by
  apply le_of_mul_le_mul_right _ (sub_pos.mpr sep)
  linarith only [atCurve,atPoint]

theorem order (X z x a U J : ℝ) (lt : X < z) (ne : x ≠ a)
    (first : 0 ≤ (X-z)*(x-a)) (second : 0 ≤ (U+J)*(x-a)) :
    x < a ∧ J ≤ -U := by
  have lt' : x < a := by
    rcases ne.lt_or_gt with h|h
    · exact h
    · exact False.elim ((not_lt_of_ge first)
        (mul_neg_of_neg_of_pos (sub_neg.mpr lt) (sub_pos.mpr h)))
  refine ⟨lt', ?_⟩
  apply le_of_mul_le_mul_right _ (sub_pos.mpr lt')
  linarith only [second]

theorem mean (X U w x : ℝ) (balance : X+U=w) (err : U/2 ≤ w-x) :
    -U/2 ≤ X-x := by
  linarith only [balance,err]

theorem flux (X J t f' e : ℝ) :
    -(X-J+e)-t*f'+X = J-t*f'-e := by ring

theorem level (ρ c f : ℝ) :
    (c-f)*(ρ*f) - (c-f)^2*ρ/2 = ρ*(c*(c-f)-3*((c-f)^2/2)) := by
  ring

theorem cut (p a b x : ℝ) :
    p*((p*a+(1-p)*b)-x)-p*(a-x) = p*(1-p)*(b-a) := by
  ring

theorem band (M c K R : ℝ) (hK : 0 < K) (hc : 0 < c) (hR : 0 < R) :
    (2*K*R^2/c)*(M*c/(4*K*R^2)) = M/2 := by
  field_simp
  ring

theorem area (r c K R : ℝ) (hK : 0 < K) (hR : 0 < R) :
    let M := c*r/6
    1/2*(M/2)*(M*c/(4*K*R^2)) = c^3*(r/R)^2/(576*K) := by
  dsimp
  field_simp
  ring

theorem differential (ρ k c R E G F G' I d : ℝ)
    (hp : 0 < ρ) (hc : 0 < c) (hd : 0 ≤ d)
    (inc : F ≤ G') (lo : k*c^3*R ≤ I+E)
    (hi : I ≤ ρ*(c*F-3*G)+ρ*d*c*F) :
    k*c^3*R/ρ-E/ρ ≤ c*(1+d)*G'-3*G := by
  have h := mul_le_mul_of_nonneg_left inc (by positivity : 0 ≤ ρ*c*(1+d))
  rw [← sub_div, div_le_iff₀ hp]
  linarith only [h,lo,hi]

theorem integratingFactor (c d G F : ℝ) (hc : 0 < c) :
    ((1+d)^5/c^4)*(c*(1+d)*F-3*G) =
      (1+d)^6/c^3*F + (6*(1+d)^5*(d/(2*c))/c^3-3*(1+d)^6/c^4)*G := by
  field_simp
  ring

#print axioms support
#print axioms order
#print axioms mean
#print axioms flux
#print axioms level
#print axioms cut
#print axioms band
#print axioms area
#print axioms differential
#print axioms integratingFactor

end OrourkeSofa.ValleyFlux

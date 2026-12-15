import SwitchTorque
import Mathlib.Tactic.Ring

/-!
# Two cuts and a contraction in a supporting plane

Finite steps of FLAT_CUTS.md. The geometric and measure arguments are separate.
-/

namespace OrourkeSofa.FlatCuts

/-- The correction divides the available leading change equally between
width slack and the height inequality, after the indicated rescaling. -/
theorem direction (k D p ξ v : ℝ) (h : 0 < ξ*(1-p-k*D)) (hp : 0 < k*D)
    (hv : 2*D*v = ξ*(1-p+k*D)) :
    0 < ξ*(1-p)-v*D ∧ 0 < k*(v-ξ*k) := by
  constructor
  · linarith only [h,hv]
  · have pos : 0 < D*(v-ξ*k) := by linarith only [h,hv]
    have z : 0 < k*D*(D*(v-ξ*k)) := mul_pos hp pos
    by_contra! neg
    linarith only [z, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg D) neg]

/-- If the old tilt has the opposite sign, the slope can stay fixed. -/
theorem opposite (k D : ℝ) (hk : k ≠ 0) (h : k*D < 0) :
    0 < -k*D ∧ 0 < k*(k-0*k) := by
  rw [zero_mul, sub_zero, neg_mul]
  exact ⟨neg_pos.mpr h, by simpa only [sq] using sq_pos_of_ne_zero hk⟩

/-- A strict height rate covers the direct interpolation cost uniformly. -/
theorem height (J h l c r y : ℝ) (hl : 0 ≤ l) (hj : c ≤ J*r)
    (bound : y ≤ 1+c*h^2*l-r*h*(J*h*l)) : y ≤ 1 := by
  linarith only [bound,mul_le_mul_of_nonneg_right hj (mul_nonneg (sq_nonneg h) hl)]

/-- A pair from one full row is tested against the other one. -/
theorem pair (u v e d q l z j j' : ℝ) (old : z+u*q+e*l=j)
    (new : z+v*q+d*l ≤ j') : (d-e)*l ≤ j'-j-(v-u)*q := by
  linarith only [old,new]

/-- Absorb the change of normalization in the difference of tilts. -/
theorem tilt (t a c u e : ℝ) (he : 0 ≤ e) (small : 2*t^2 ≤ a)
    (test : a*e ≤ c*t*u+t^2*e) : a*e ≤ 2*c*t*u := by
  linarith only [test, mul_le_mul_of_nonneg_right small he]

/-- Two supporting inequalities imply the monotone gradient inequality. -/
theorem monotone (u v e d A B x y l m : ℝ)
    (h : v*x+d*l-B ≤ u*x+e*l-A) (g : u*y+e*m-A ≤ v*y+d*m-B) :
    0 ≤ (v-u)*(y-x)+(d-e)*(m-l) := by linarith only [h,g]

/-- Distinct ordered slopes cannot support coordinates in reverse order
with a fixed gap on the scale of the band. -/
theorem ordered (s t x y e l c : ℝ) (hs : 0 < s) (ht : 0 < t)
    (gap : y-x ≤ -t) (tilt : |e| ≤ c*s) (small : c*|l| ≤ t/2)
    (h : 0 ≤ s*(y-x)+e*l) : False := by
  have b : e*l ≤ c*s*|l| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right tilt (abs_nonneg l)
  linarith only [h,b,mul_le_mul_of_nonneg_left gap hs.le,
    mul_le_mul_of_nonneg_left small hs.le,mul_pos hs ht]

/-- The complement of the contracted face has three quarters of its area. -/
theorem complement (total center image rest : ℝ)
    (mid : 2*image=center+total) (mean : 4*total=image+3*rest) :
    6*(rest-total)=total-center := by linarith only [mid,mean]

/-- An outlier on either side forces a point strictly on the other side. -/
theorem sides (total center rest a e : ℝ) (err : |total-a| ≤ e/100)
    (bal : 6*(rest-total)=total-center) :
    (center ≤ a-e → a+e/12 ≤ rest) ∧ (a+e ≤ center → rest ≤ a-e/12) := by
  obtain ⟨l,u⟩ := abs_le.mp err
  have he : 0 ≤ e := by linarith only [l,u]
  constructor <;> intro h <;> linarith only [bal,he,h,l,u]

/-- Nearby derivatives on the two sides of the limiting corner are
strictly separated from the exceptional slope coefficient. -/
theorem cuts (a r s x y e : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hx : x ≤ a-e) (hy : a+e ≤ y)
    (left : a*(1-r) < e) (right : a*(s-1) < e) :
    x/r < a ∧ a < y/s := by
  rw [div_lt_iff₀ hr,lt_div_iff₀ hs]
  constructor <;> linarith only [hx,hy,left,right]

#print axioms direction
#print axioms opposite
#print axioms height
#print axioms pair
#print axioms tilt
#print axioms monotone
#print axioms ordered
#print axioms complement
#print axioms sides
#print axioms cuts

end OrourkeSofa.FlatCuts

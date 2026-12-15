import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Scalar steps for the half ray and the radial defect

See HALF_RAY.md and RADIAL_AREA.md for the convex and measure arguments.
-/

namespace OrourkeSofa.RadialArea

theorem quadrant (X Y x a b c : ℝ)
    (other : c ≤ 0) (balance : a+c = 0)
    (direction : (X-x)*b = Y*a) (mean : 0 < b) (sample : 0 < Y) :
    x ≤ X := by
  apply le_of_sub_nonneg
  apply nonneg_of_mul_nonneg_left _ mean
  rw [direction]
  exact mul_nonneg sample.le (by linarith only [other,balance])

theorem slope (x X Y s t : ℝ) (hY : 0 < Y) (test : 0 ≤ (X-X)*(x-X)+Y*(t-s)) :
    s ≤ t := by
  rw [sub_self,zero_mul,zero_add] at test
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right test hY)

theorem axes (y x ρ : ℝ) (hp : y ≤ 0) (hq : x ≤ 0) (scale : 0 < ρ)
    (rot : x = -ρ*y) : y = 0 := by
  have hy : 0 ≤ ρ * y := by linarith only [hq,rot]
  exact le_antisymm hp (nonneg_of_mul_nonneg_right hy scale)

theorem depth (k p q A : ℝ) (hk : 0 < k) (cost : k*p^2 ≤ p*q-A) :
    A ≤ q^2/(4*k) := by
  apply (le_div_iff₀ (by positivity : 0 < 4*k)).mpr
  linarith only [mul_le_mul_of_nonneg_left cost hk.le, sq_nonneg (2*k*p-q)]

theorem resultant (w u d₁ d₂ A₁ A₂ : ℝ)
    (hw : 0 ≤ w) (unit : u = (1+w)^2-1) (width : A₁+A₂ = w)
    (moment : d₁+2*A₁+(d₂+2*A₂) = u/(1+w)) :
    d₁+d₂ = -w^2/(1+w) := by
  have hpos : 0 < 1+w := by positivity
  rw [eq_div_iff hpos.ne'] at moment ⊢
  linarith only [moment,unit,congrArg (fun a : ℝ => a*(1+w)) width]

theorem weighted (m n u v : ℝ) (hm : m+n ≤ 0) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u*m+v*n ≤ (u-v)*(m-n)/2 := by
  linarith only [mul_nonpos_of_nonneg_of_nonpos (add_nonneg hu hv) hm]

theorem divergence (F A e s : ℝ) (hF : 0 ≤ F) (he : 0 < e)
    (hs : s = F+A) :
    2/(F+e)-s/(F+e)^2 = (F-A+2*e)/(F+e)^2 := by
  rw [hs]
  field_simp
  ring

theorem difference (F A e : ℝ) (hF : 0 ≤ F) (hA : 0 ≤ A) (he : 0 < e) :
    (F-A)/(A+e)^2-(F-A)/(F+e)^2 =
      (F-A)^2*(F+A+2*e)/((F+e)^2*(A+e)^2) := by
  field_simp
  ring

theorem normalized (r F A : ℝ) (hF : 0 < F) (hA : 0 < A) :
    r^2*((F-A)^2*(F+A)/(F^2*A^2)) =
      (r^2/F)*(1-A/F)^2*(1+A/F)/(A/F)^2 := by
  field_simp

theorem slow (k g b : ℝ) (hg : 0 ≤ g) (bound : k*g ≤ 1)
    (hb : 0 < b) (small : b ≤ 2) :
    k*(g*(1-b))^2/2 ≤ g*(1-b)^2*(1+b)/b^2 := by
  have ratio : k*g*b^2 ≤ 2*(1+b) := by
    linarith only [mul_le_mul_of_nonneg_right bound (sq_nonneg b),
      mul_le_mul_of_nonneg_right small hb.le]
  apply (le_div_iff₀ (sq_pos_of_pos hb)).mpr
  linarith only [mul_le_mul_of_nonneg_right ratio
    (mul_nonneg hg (sq_nonneg (1-b)))]

theorem fast (g b : ℝ) (hg : 0 ≤ g) (large : 2 < b) :
    -(g*(1-b))/2 ≤ g*(1-b)^2*(1+b)/b^2 := by
  have hb : 0 < b := by linarith only [large]
  apply (le_div_iff₀ (sq_pos_of_pos hb)).mpr
  have ratio : b^2 ≤ 2*(b-1)*(1+b) := by
    linarith only [hb,large,mul_le_mul_of_nonneg_right large.le hb.le]
  linarith only [mul_le_mul_of_nonneg_right ratio
    (mul_nonneg hg (by linarith only [large] : 0 ≤ b-1))]

theorem euler (s f f' ρ : ℝ) (hρ : 0 < ρ)
    (diff : s*(1-ρ*f')+f*(f'+ρ) = s+f*f') :
    s*f' = f := by
  apply mul_left_cancel₀ hρ.ne'
  linarith only [diff]

#print axioms quadrant
#print axioms slope
#print axioms axes
#print axioms depth
#print axioms resultant
#print axioms weighted
#print axioms divergence
#print axioms difference
#print axioms normalized
#print axioms slow
#print axioms fast
#print axioms euler

end OrourkeSofa.RadialArea

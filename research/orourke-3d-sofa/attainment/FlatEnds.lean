import SwitchTorque
import Mathlib.Tactic.Ring

/-!
# Finite estimates for FLAT_ENDS.md

The signed moment comparison keeps both height types through integration.
The small boxes at the ends use the individual endpoint bound in END_PRESSURE.md.
-/

namespace OrourkeSofa.FlatEnds

/-- The mass outside twice the mean bound cannot exceed half the total. -/
theorem half (inside outside total mean r : ℝ) (hr : 0 < r)
    (split : inside+outside=total) (tail : 2*r*outside ≤ mean)
    (bound : mean ≤ r*total) : total ≤ 2*inside := by
  apply le_of_mul_le_mul_left _ hr
  linarith only [tail,bound,congrArg (fun z => r*z) split]

/-- The three pairwise areas for a box at the top. -/
theorem top_box (t : ℝ) (ht : t ≤ 1) (nonneg : 0 ≤ t) :
    t*t^2+t*t^2+t^2*t^2 ≤ 3*t^3 := by
  linarith only [mul_nonneg (pow_nonneg nonneg 3) (sub_nonneg.mpr ht)]

/-- The bottom comparison on the sign that penalizes positive abscissae.
The support probe is taken at twice the coefficient in the height bound. -/
theorem probe (x y t q r C : ℝ) (h : x ≤ C*t*q)
    (hy : y ≤ C*t^2*q) (test : 2*C*t*q ≤ x+r) (ht : 0 ≤ t) :
    x ≤ r ∧ y ≤ t*r ∧ C*t*q ≤ r := by
  have bound : C*t*q ≤ r := by linarith only [h,test]
  exact ⟨h.trans bound, by linarith only [hy,mul_le_mul_of_nonneg_left bound ht],bound⟩

/-- At a bottom point the probes at opposite signs control its displacement
from the first contact line. -/
theorem bottom_box (x q s R E : ℝ) (hx : x ≤ R) (hs : 0 < s)
    (pos : -x+s*q ≤ E) (neg : -x-s*q ≤ E) : |q| ≤ (R+E)/s := by
  apply (le_div_iff₀ hs).mpr
  rw [← abs_of_pos hs, ← abs_mul]
  exact abs_le.mpr ⟨by linarith only [neg,hx],by linarith only [pos,hx]⟩

/-- The lower coefficient is positive when the two signs disagree. -/
theorem lower (a x m b r c C : ℝ) (hc : c ≤ a) (ha : 0 ≤ a) (hC : a ≤ C)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (hm : x/2-r ≤ m) (hb : b ≤ r) :
    c*x/2-2*C*r ≤ a*(m-b) := by
  linarith only [mul_le_mul_of_nonneg_right hc hx,mul_le_mul_of_nonneg_right hC hr,
    mul_le_mul_of_nonneg_left hm ha,mul_le_mul_of_nonneg_left hb ha]

/-- Only the signed residual R from the first graph needs a primitive. -/
theorem signed (X Z L U R B a b c d : ℝ) (bal : X+Z+L+U=0)
    (hx : -a ≤ X+R) (hz : -b ≤ Z) (hl : B-c ≤ L) (hu : -d ≤ U) :
    B ≤ R+a+b+c+d := by linarith only [bal,hx,hz,hl,hu]

/-- The tail in the abscissa is paid for by the first moment. -/
theorem absorb (L B T K C small err : ℝ) (hl : 0 ≤ L) (ht : 0 < T)
    (hk : 2*C ≤ K) (split : K*T*(L-small) ≤ B)
    (cost : B ≤ T*(err+C*L)) : K*L ≤ 2*K*small+2*err := by
  apply le_of_mul_le_mul_left _ ht
  linarith only [split,cost,mul_le_mul_of_nonneg_right hk (mul_nonneg ht.le hl)]

/-- The exponent supplied by the bottom box and the two height comparisons. -/
theorem steps (x q y z w : ℝ) (hq : q*(2+x)=1+x) (hy : y*(2+q)=q)
    (hz : 2*z=1+y) (hw : w*(1+z)=z) :
    y*(5+3*x)=1+x ∧ z*(5+3*x)=3+2*x ∧ w*(8+5*x)=3+2*x := by
  have h : y*(5+3*x)=1+x := by
    linarith only [hq,congrArg (fun r => y*r) hq,congrArg (fun r => r*(2+x)) hy]
  have h' : z*(5+3*x)=3+2*x := by
    linarith only [h,congrArg (fun r => r*(5+3*x)) hz]
  refine ⟨h,h',?_⟩
  linarith only [h',congrArg (fun r => w*r) h',congrArg (fun r => r*(5+3*x)) hw]

theorem fixed (s x : ℝ) (hs : s^2=6) (hx : 5*x=2*s-3) :
    x*(8+5*x)=3+2*x := by
  rw [show x=(2*s-3)/5 by linarith only [hx]]
  linarith only [hs]

/-- For two direct area estimates both rows have the same exponent update. -/
theorem both (s x z w : ℝ) (hs : s^2=2) (hx : x=s-1)
    (hz : 2*z=1+x) (hw : w*(1+z)=z) :
    w*(3+x)=1+x ∧ x*(3+x)=1+x ∧ s*z=1 := by
  subst x
  refine ⟨?_,by linarith only [hs],?_⟩
  · linarith only [hz,hw,congrArg (fun r => w*r) hz]
  · linarith only [hs,congrArg (fun r => s*r) hz]

#print axioms half
#print axioms top_box
#print axioms probe
#print axioms bottom_box
#print axioms lower
#print axioms signed
#print axioms absorb
#print axioms steps
#print axioms fixed
#print axioms both

end OrourkeSofa.FlatEnds

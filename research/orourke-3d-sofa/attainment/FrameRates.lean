import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rates of the middle component of a rotation

Rows before normalization are (1,c,t) and (−v,a,1), with v = t + ac.
The direction (x,y,z) is fixed in the material. All coordinates here
are in the original right-handed frame.
-/

namespace OrourkeSofa.FrameRates

noncomputable section

def widthSq (c t : ℝ) : ℝ := 1 + c^2 + t^2

def numer (c t a v x y z : ℝ) : ℝ :=
  (a*t-c)*x + (1+v*t)*y - (v*c+a)*z

def height (c t a v x y z : ℝ) : ℝ :=
  numer c t a v x y z / √(widthSq c t * widthSq a v)

def rateNumer (c t a v C T A V x y z : ℝ) : ℝ :=
  (A*t+a*T-C)*x + (V*t+v*T)*y - (V*c+v*C+A)*z

def scaledRate (c t a v C T A V x y z : ℝ) : ℝ :=
  rateNumer c t a v C T A V x y z -
  numer c t a v x y z * ((c*C+t*T)/widthSq c t + (a*A+v*V)/widthSq a v)

private lemma norm_pos (a b : ℝ) : 0 < widthSq a b := by
  unfold widthSq
  positivity

/-- The logarithmic derivative has two distinct squared denominators. -/
theorem normalize {c t a v : ℝ → ℝ} {C T A V s : ℝ} (x y z : ℝ)
    (hc : HasDerivAt c C s) (ht : HasDerivAt t T s)
    (ha : HasDerivAt a A s) (hv : HasDerivAt v V s) :
    HasDerivAt (fun r => height (c r) (t r) (a r) (v r) x y z)
      (scaledRate (c s) (t s) (a s) (v s) C T A V x y z /
        √(widthSq (c s) (t s) * widthSq (a s) (v s))) s := by
  have n : HasDerivAt (fun r => numer (c r) (t r) (a r) (v r) x y z)
      (rateNumer (c s) (t s) (a s) (v s) C T A V x y z) s := by
    convert ((((ha.mul ht).sub hc).mul_const x).add
      (((hv.mul ht).const_add 1).mul_const y)).sub (((hv.mul hc).add ha).mul_const z) using 1
    · rfl
    · unfold rateNumer
      ring
  have w : HasDerivAt (fun r => widthSq (c r) (t r)) (2*(c s*C+t s*T)) s := by
    convert ((hc.pow 2).const_add 1).add (ht.pow 2) using 1
    · rfl
    · ring
  have j : HasDerivAt (fun r => widthSq (a r) (v r)) (2*(a s*A+v s*V)) s := by
    convert ((ha.pow 2).const_add 1).add (hv.pow 2) using 1
    · rfl
    · ring
  have hw := norm_pos (c s) (t s)
  have hj := norm_pos (a s) (v s)
  have hp := mul_pos hw hj
  have hs := Real.sqrt_pos.mpr hp
  unfold height
  convert n.div ((w.mul j).sqrt hp.ne') hs.ne' using 1
  unfold scaledRate
  simp only [Pi.mul_apply]
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

set_option maxHeartbeats 1000000 in
/-- The two coefficients are the components of angular velocity
in the moving transverse directions, before normalization. -/
theorem transverse (c t a C T A x y z : ℝ) :
    let v := t+a*c
    let V := T+A*c+a*C
    scaledRate c t a v C T A V x y z =
      -(C*(1+v*t)-T*(v*c+a)) * (x+c*y+t*z) / widthSq c t +
       (V*(a*t-c)-A*(1+v*t)) * (-v*x+a*y+z) / widthSq a v := by
  dsimp only [scaledRate, rateNumer, numer]
  have hw := norm_pos c t
  have hj := norm_pos a (t+a*c)
  field_simp
  unfold widthSq
  ring

/-- Vary c at fixed (v,a). The physical derivative divides both sides
by the product of the two row norms. -/
theorem fixed_third (c t a x y z : ℝ) :
    scaledRate c t a (t+a*c) 1 (-a) 0 0 x y z =
      -widthSq a (t+a*c) * (x+c*y+t*z) / widthSq c t := by
  have h := transverse c t a 1 (-a) 0 x y z
  dsimp only at h
  rw [show -a+0*c+a*1 = 0 by ring] at h
  rw [h]
  simp only [zero_mul, sub_zero, zero_div, add_zero]
  unfold widthSq
  ring

/-- At fixed d=c+kt and a, use velocity (−k,1,0) so V=1−ka.
For a threshold-to-corner vector (0,1,k) the entire first term
is proportional to d. The second term supplies the linear rate. -/
theorem lower_corner (c t a k : ℝ) :
    let v := t+a*c
    scaledRate c t a v (-k) 1 0 (1-a*k) 0 1 k =
      (k*(1+v*t)+v*c+a) * (c+k*t) / widthSq c t +
      (1-a*k) * (a*t-c) * (a+k) / widthSq a v := by
  have h := transverse c t a (-k) 1 0 0 1 k
  dsimp only at h ⊢
  rw [show 1+0*c+a*(-k) = 1-a*k by ring] at h
  rw [h]
  ring

end

#print axioms normalize
#print axioms transverse
#print axioms fixed_third
#print axioms lower_corner

end OrourkeSofa.FrameRates

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Checks for the strip comparison

The area laws, changes of variables and compactness are analytic inputs.
The two horizontal coordinates use the signed offsets on their own sides.
-/

namespace OrourkeSofa.SlabStripLimit

/-- Ordering after absorbing the bounded error in the transverse coordinate. -/
theorem ordered (y t b c : ℝ) (d : 1 ≤ t) (err : b ≤ c) (pos : 0 ≤ c)
    (mono : 0 ≤ y*t+b) : -c ≤ y := by
  by_contra! h
  linarith only [h,mono,err,mul_le_mul_of_nonpos_left d (show y ≤ 0 by linarith)]

/-- The lower bound on the first moment controls the signed count. -/
theorem count (M L T c : ℝ) (hp : 0 < M)
    (lower : M^2 ≤ 2*L*(T*M+c*M)) : M ≤ 2*L*(T+c) := by
  apply le_of_mul_le_mul_right _ hp
  linarith only [lower]

/-- The coefficient of the quadratic term in the tilted strip. -/
theorem coefficient (a b m n : ℝ) (balance : a*m+b*n = 0) :
    a*m^2+b*n^2 = a*m*(m-n) := by
  linarith only [congrArg (fun z : ℝ => z*n) balance]

theorem supportSum (a b m n t x : ℝ)
    (total : a+b=1) (balance : a*m+b*n=0) :
    a*(t+m*x)^2/2+b*(t+n*x)^2/2-(t^2+x^2)/2 =
      (a*m^2+b*n^2-1)*x^2/2 := by
  linarith only [congrArg (fun z : ℝ => z*t^2) total,
    congrArg (fun z : ℝ => z*x*t) balance]

/-- Conditional deviations are defined using the same label. -/
theorem critical (a b m n x t y z u v : ℝ)
    (total : a+b=1) (balance : a*m+b*n=0) (crit : a*m^2+b*n^2=1)
    (first : m*y+u+n*z+v=x) (second : y+z=t) :
    (m-n)*(y-a*(t+m*x))+u+v=0 := by
  have c := coefficient a b m n balance
  have d : a*(m-n) = -n := by
    linarith only [congrArg (fun z : ℝ => z*n) total,balance]
  linarith only [first,congrArg (fun w : ℝ => w*n) second,
    congrArg (fun w : ℝ => w*t) d,
    congrArg (fun w : ℝ => w*x) (c.symm.trans crit)]

theorem cancelCenters (d x r s e H B : ℝ) (hd : 0 < |d|)
    (diff : s-r=d*x) (averaged : |d*e+H*(s-r)| ≤ B) :
    |H*x+e| ≤ B/|d| := by
  rw [le_div_iff₀ hd, ← abs_mul]
  have h : (H*x+e)*d = d*e+H*(s-r) := by rw [diff]; ring
  rwa [h]

/-- The old and new quadratic costs at a fixed trial point. -/
theorem finiteDifference (a s z e f g v w m I : ℝ)
    (rel : f-g-m*a*s*(v-w)=a*m*I) :
    a*z^2/2-z*(a*s)+e*(f-m*(a*s)*v)+e^2*v^2/4+a*s^2/2 -
      e*(g-m*a*s*w) = a*(z-s)^2/2+e*a*m*I+e^2*v^2/4 := by
  linarith only [congrArg (fun t : ℝ => e*t) rel]

theorem strictGain (a s z e v I : ℝ) (ha : 0 < a) (he : e ≠ 0)
    (error : -(a*(z-s)^2/4) ≤ I) (nz : z=s → v ≠ 0) :
    0 < a*(z-s)^2/2+I+e^2*v^2/4 := by
  by_cases h : z=s
  · have hp := mul_pos (sq_pos_of_ne_zero he) (sq_pos_of_ne_zero (nz h))
    linarith only [hp,error,mul_nonneg ha.le (sq_nonneg (z-s))]
  have hp := mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  linarith only [hp,error,mul_nonneg (sq_nonneg e) (sq_nonneg v)]

theorem cancelLinear (a b L M m n v e f s : ℝ)
    (pair : L*a=M*b) (drift : m*a+n*b=0) :
    L*a*(e*(f-m*a*s*v))+M*b*(e*(-f-n*b*s*v))=0 := by
  rw [pair]
  linarith only [congrArg (fun w : ℝ => w*M*b*e*s*v) drift]

#print axioms ordered
#print axioms count
#print axioms coefficient
#print axioms supportSum
#print axioms critical
#print axioms cancelCenters
#print axioms finiteDifference
#print axioms strictGain
#print axioms cancelLinear

end OrourkeSofa.SlabStripLimit

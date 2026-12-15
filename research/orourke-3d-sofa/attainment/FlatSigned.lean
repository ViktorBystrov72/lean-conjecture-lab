import SwitchTorque
import Mathlib.Tactic.Ring

/-!
# A signed first moment in FLAT_SIGNED.md

The first moment is kept with its sign through the horizontal integral.
The mass estimates allow the first or second transverse weight to vanish.
-/

namespace OrourkeSofa.FlatSigned

/-- If all the selected upper differences point down and the other
height type is absent, a nonpositive second height rules out the upper load. -/
theorem upper (z u c m : ℝ) (hc : 0 < c) (hm : 0 ≤ m)
    (balance : z = -u) (signZ : z ≤ 0) (signU : u ≤ -c*m) : m = 0 := by
  by_contra no
  have pos := mul_pos hc (lt_of_le_of_ne hm (Ne.symm no))
  linarith only [pos, balance, signZ, signU]

/-- The normal component in the projection onto the first free graph
must multiply both the moment and the derivative term. -/
theorem residual (q b k t d x w s F : ℝ) :
    s*(q-b+(k*(d-k*t)-t)*x)/w + s*(F-q)/w =
      s*((F-(1+k^2)*t)-b+(1+k^2)*t*(1-x)+k*d*x)/w := by ring

/-- Keeping the moment with coefficient one, before estimating the integral. -/
theorem packet (x z l r g a b c : ℝ) (balance : x+z+l=0)
    (lower : -a ≤ l) (second : g-b ≤ z) (first : x+r ≥ -c) :
    g ≤ r+a+b+c := by
  linarith only [balance,lower,second,first]

/-- Only the part of the graph where the clipped function is not constant
needs a derivative. On the omitted part the first mass is small. -/
theorem clipped (x r m y a b : ℝ) (hx : -a*m ≤ x)
    (hr : -a*m ≤ r) (ha : 0 ≤ a) (small : m ≤ b*y) :
    x+r ≥ -2*a*b*y := by
  linarith only [hx,hr,mul_le_mul_of_nonneg_left small ha]

/-- Signed area balance and the rectangle estimate with radius R.
The constant H includes the projected area of the rectangle. -/
theorem charge (G Z R H c : ℝ) (hr : 0 < R) (hz : 0 ≤ Z)
    (project : R*Z ≤ R*H+G) (cost : G ≤ c*Z+R*H)
    (absorb : 2*c ≤ R) : Z ≤ 4*H ∧ G ≤ 3*R*H := by
  have bound := mul_le_mul_of_nonneg_right absorb hz
  have h : R*Z ≤ 4*R*H := by linarith only [project,cost,bound]
  constructor
  · apply le_of_mul_le_mul_left _ hr
    linarith only [h]
  · linarith only [h,cost,bound]

/-- Write W = r³ and take R = r². Then R times the rectangle area
has precisely the size of the signed error. -/
theorem radius (r T W R : ℝ) (hw : W = r^3) (hr : R = r^2) :
    R*(T*R^2) = T*W^2 := by rw [hw, hr]; ring

/-- The ratio of the two coefficients tends to zero when T ≤ W and W → 0.
Here a represents the coefficient sqrt(T*W). -/
theorem ratio (T W a : ℝ) (ht : T ≤ W) (hw : 0 ≤ W) (ha : a^2 = T*W) :
    a ≤ W := by
  by_contra! h
  have less := mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg (hw.trans_lt h) hw)
  linarith only [less,ha,mul_le_mul_of_nonneg_right ht hw]

/-- Exponent update for the second modulus, the first height and the first modulus. -/
theorem steps (x y z w : ℝ) (h : y*(3+2*x) = 2*x) (h' : 2*z = 1+y)
    (h'' : w*(1+z) = z) : z*(6+4*x) = 3+4*x ∧ w*(9+8*x) = 3+4*x := by
  have hz : z*(6+4*x) = 3+4*x := by
    linarith only [h, congrArg (fun r => r*(3+2*x)) h']
  refine ⟨hz, ?_⟩
  linarith only [hz, congrArg (fun r => w*r) hz, congrArg (fun r => r*(6+4*x)) h'']

/-- Numerators of the increment and the distance to the fixed point. -/
theorem fixed (x : ℝ) :
    3+4*x-x*(9+8*x) = (3-8*x)*(1+x) ∧
    3*(9+8*x)-8*(3+4*x) = 3-8*x := by constructor <;> ring

#print axioms upper
#print axioms residual
#print axioms packet
#print axioms clipped
#print axioms charge
#print axioms radius
#print axioms ratio
#print axioms steps
#print axioms fixed

end OrourkeSofa.FlatSigned

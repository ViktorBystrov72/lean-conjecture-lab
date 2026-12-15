import SwitchTorque
import FrameRates
import Mathlib.Tactic.Ring

/-!
# A horizontal contact line in the second row

Scalar steps for FLAT_ROW.md and the lower join in CURVATURE_CUTS.md.
Packet coordinates refer to the current world frame. Material coordinates
in the middle row derivative refer to the frame at the switch.
-/

namespace OrourkeSofa.FlatRow
open SwitchTorque FrameRates

/-- A first-row height gap gives a small relative weight even when
both transverse weights tend to zero. -/
theorem transverse_weight (X Z L U : V) (c C t x z : ℝ)
    (eq : moment X Z L U = 0) (hx : c*x ≤ |X.2.2|)
    (hz : |Z.1| ≤ C*t*z) : c*x ≤ C*t*z := by
  rw [(components X Z L U eq).2.1, abs_neg] at hx
  exact hx.trans hz

/-- For an upper height packet a lower bound on the horizontal component
and an upper bound on its vertical component give the reverse inequality. -/
theorem upper_weight (X Z U : V) (c C D t x z u : ℝ)
    (eq : moment X Z 0 U = 0) (hc : 0 ≤ c) (ht : 0 ≤ t) (hC : 0 ≤ C)
    (hz : c*z ≤ -Z.2.1) (cost : U.2.2 ≤ C*t^2*u)
    (load : c*t*u ≤ |U.1|) (size : |X.2.1| ≤ D*x) :
    c*(c*z) ≤ C*t*(D*x) := by
  obtain ⟨h,_,b⟩ := components X Z 0 U eq
  simp only [Prod.fst_zero,Prod.snd_zero,zero_sub,add_zero] at h b
  rw [h, neg_neg] at hz
  rw [b] at load
  linarith only [mul_le_mul_of_nonneg_left (hz.trans cost) hc,
    mul_le_mul_of_nonneg_left (load.trans size) (mul_nonneg hC ht)]

/-- Positive weights in both directions cannot satisfy both estimates
for small angles. -/
theorem incompatible (x z u v : ℝ) (hz : 0 < z) (hv : 0 ≤ v)
    (hx : x ≤ u*z) (hr : z ≤ v*x) (small : v*u < 1) : False := by
  linarith only [hr, mul_le_mul_of_nonneg_left hx hv, mul_lt_mul_of_pos_right small hz]

/-- Width, horizontal displacement and height at a paired patch. -/
theorem patch (P L c C M : ℝ) (hp : 0 < P)
    (bounds : c*P*L^2 ≤ C*P^2*M) : c*L^2 ≤ C*P*M := by
  apply le_of_mul_le_mul_left _ hp
  linarith only [bounds]

/-- At fixed c and a, changing the unnormalized third slope v changes
 t at the same rate. This identity is before the common division by jw. -/
theorem lower_rate (c t a x y z : ℝ) :
    let v := t+a*c
    scaledRate c t a v 0 1 0 1 x y z =
      (v*c+a) * (x+c*y+t*z) / widthSq c t +
       (a*t-c) * (-v*x+a*y+z) / widthSq a v := by
  have h := transverse c t a 0 1 0 x y z
  dsimp only at h ⊢
  simp only [zero_mul, mul_zero, add_zero, zero_sub, one_mul, neg_neg, sub_zero] at h
  exact h

/-- Absorb the direct height error by the short decrease in signed slope. -/
theorem lower_gain (r l k J C height : ℝ) (hl : 0 ≤ l)
    (scale : C ≤ J*k^2) (bound : height ≤ 1+C*r^2*l-k^2*r*(J*r*l)) :
    height ≤ 1 := by
  linarith only [bound, mul_le_mul_of_nonneg_right scale (mul_nonneg (sq_nonneg r) hl)]

/-- One inner displacement and one outer displacement suffice for all
points in the narrow strip at the second singleton. -/
theorem second_wall (D q r A inner outer a b : ℝ) (hp : 0 ≤ D)
    (strip : |q| ≤ A*r) (rotation : |a| ≤ D*|q|) (width : |b| ≤ A*r*D)
    (hi : 0 ≤ inner) (ho : 0 ≤ outer) :
    0 ≤ inner + A*r*D + a ∧ -(3*A*r*D) ≤ outer + b - A*r*D - a := by
  have h : |a| ≤ D*(A*r) := rotation.trans (mul_le_mul_of_nonneg_left strip hp)
  constructor
  · linarith only [hi, (abs_le.mp h).1]
  · linarith only [ho, (abs_le.mp width).1, (abs_le.mp h).2]

#print axioms transverse_weight
#print axioms upper_weight
#print axioms incompatible
#print axioms patch
#print axioms lower_rate
#print axioms lower_gain
#print axioms second_wall

end OrourkeSofa.FlatRow

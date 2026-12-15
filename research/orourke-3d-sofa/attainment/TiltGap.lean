import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite estimates for TILT_CUT.md and TILT_GAP.md.
The limiting arguments and the change of the rotation trace are in the notes.
-/

namespace OrourkeSofa.TiltGap

theorem segment (l u v U V x a : ℝ) :
    (1-l)*u+l*U+a*((1-l)*v+l*V)*x =
      (1-l)*(u+a*v*x)+l*(U+a*V*x) := by ring

theorem fixedTilt (l f g d : ℝ) (hl : 0 ≤ l) (hu : l ≤ 1)
    (hp : f ≤ d) (hq : g ≤ d) : (1-l)*f+l*g ≤ d := by
  linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hq hl]

theorem endBox (L Y X C : ℝ) (hL : 0 < L) (hY : 0 ≤ Y) (hX : X ≤ 1)
    (cut : Y+L*(1-X) ≤ C*L^2) : Y ≤ C*L^2 ∧ 1-X ≤ C*L := by
  constructor
  · linarith only [cut,mul_nonneg hL.le (sub_nonneg.mpr hX)]
  · apply le_of_mul_le_mul_left _ hL
    linarith only [cut,hY]

theorem pairSize (r p q h d : ℝ) (hp : h^2 ≤ 3*p) (hq : d^2 ≤ 3*q)
    (hpos : 0 < h+d) (gap : p+q < r*(h+d)) : h+d < 6*r := by
  apply lt_of_mul_lt_mul_right _ hpos.le
  linarith only [hp,hq,gap,sq_nonneg (h-d)]

theorem compulsory (s d Q a b : ℝ) (h : 0 ≤ s)
    (loss : Q ≤ a*s) (slack : (a+b)*s^2 < s-d) :
    0 < -d+s*(1-Q)-b*s^2 := by
  linarith only [slack,mul_le_mul_of_nonneg_left loss h]

theorem transport (r s d h p q : ℝ) :
    (r*(h+d)-p-q-r^2/2)-(s*(h+d)-p-q-s^2/2) =
      -(s-r)*h+((s-d)^2-(r-d)^2)/2 := by ring

theorem transferLoss (r s d h C : ℝ) (hr : r ≤ s) (hh : 0 ≤ h)
    (lo : 0 ≤ s-d) (hi : s-d ≤ 2*C*r^2) :
    -(s-r)*h+((s-d)^2-(r-d)^2)/2 ≤ 2*C^2*r^4 := by
  linarith only [mul_nonneg (sub_nonneg.mpr hr) hh,sq_nonneg (r-d),
    mul_self_le_mul_self lo hi]

theorem signCost (t T z w a b : ℝ) (ht : 0 ≤ t) (upper : t ≤ T)
    (hb : 0 ≤ b) (hz : a-z ≤ b) (hw : w-a ≤ b) :
    t*(w-z)+t^2/2 ≤ 2*T*b+T^2/2 := by
  have pair : w-z ≤ 2*b := by linarith only [hz,hw]
  linarith only [mul_le_mul_of_nonneg_left pair ht,
    mul_le_mul_of_nonneg_right upper hb,mul_self_le_mul_self ht upper]

theorem rootError (r a : ℝ) (ha : 1 ≤ a) (eq : a^2 = 1+r^2) :
    0 ≤ r^2/2-(a-1) ∧ r^2/2-(a-1) ≤ r^4/8 := by
  have lower : 0 ≤ r^2/2-(a-1) := by linarith only [eq,sq_nonneg (a-1)]
  refine ⟨lower, ?_⟩
  have bd : a-1 ≤ r^2/2 := by linarith only [lower]
  linarith only [eq,mul_self_le_mul_self (sub_nonneg.mpr ha) bd]

#print axioms segment
#print axioms fixedTilt
#print axioms endBox
#print axioms pairSize
#print axioms compulsory
#print axioms transport
#print axioms transferLoss
#print axioms signCost
#print axioms rootError

end OrourkeSofa.TiltGap

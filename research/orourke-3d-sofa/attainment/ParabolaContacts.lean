import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Scalar checks for the lower parabola contact test

See PARABOLA_CONTACTS.md for the geometric hypotheses and the
measure and differentiation arguments.
-/

namespace OrourkeSofa.ParabolaContacts

theorem sample (C a b x t X Y : ℝ) :
    C + (x-a)*X + (t-b)*Y - x^2/2 =
      C - a^2/2 + (t-b)*Y + (x-a)*(X-a) - (x-a)^2/2 := by
  ring

theorem transverse (p h s q H U : ℝ) :
    -(s+U)*q - (h+p)*H + h*H =
      -(s*q + p*H) - U*q := by
  ring

theorem integrateParts (ρ e p X I : ℝ) :
    ρ*e*(X*p-I) - ρ*e*I = ρ*e*(X*p-2*I) := by
  ring

theorem monotoneGap (w x D L t c e : ℝ) (he : 0 < e)
    (width : -(c*L*t^2/2) ≤ w-x) (grad : D ≤ -c*L*t^2) :
    c*L*t^2/(2*e) ≤ (w-x-D)/e := by
  field_simp
  linarith only [width, grad]

theorem quotient (x p I : ℝ) (hx : 0 < x) :
    p/x^2 - 2*I/x^3 = (x*p-2*I)/x^3 := by
  field_simp

theorem propagate (p b I z K E d a : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hE : 0 ≤ E) (atRight : b*p - 2*I ≤ K*d^4*b^3+E)
    (upper : I/b^2 ≤ z + K*d^4*b + E/(2*a^2)) :
    p ≤ 2*b*z + 3*K*d^4*b^2 + 2*b*E/a^2 := by
  have hb := ha.trans_le hab
  have rhs := (div_le_iff₀ (by positivity : 0 < b^2)).mp upper
  have grow := mul_le_mul_of_nonneg_left
    (mul_self_le_mul_self ha.le hab) hE
  apply le_of_mul_le_mul_left _ hb
  have cmp : E ≤ b^2*E/a^2 := by
    rw [le_div_iff₀ (by positivity : 0 < a^2)]
    linarith only [grow]
  have step : 2*I ≤ 2*b^2*z + 2*K*d^4*b^3 + b^2*E/a^2 := by
    calc
      2*I ≤ 2*((z + K*d^4*b + E/(2*a^2))*b^2) := by linarith only [rhs]
      _ = _ := by field_simp
  simp only [div_eq_mul_inv] at step cmp ⊢
  linarith only [atRight, step, cmp]

theorem exponentFirst (d : ℝ) (hd : 0 < d) :
    d^5*d^32/(d^10)^2 = d^3*(d^4*(d^5)^2) := by
  field_simp

theorem exponentSecond (d : ℝ) (hd : 0 < d) :
    d^32/(d^5)^2 = d^18*d^4 := by
  field_simp

theorem exponentGap (d : ℝ) :
    d^63 = d^3*(d^24*d^36) := by
  ring

theorem coneSlope (v w g h a b K : ℝ) (lt : v < w)
    (lo : a*(w-v) ≤ h-g)
    (hi : b*(v-w) ≤ g-h)
    (left : h-g-a*(w-v) ≤ K*(w-v)^2)
    (right : g-h-b*(v-w) ≤ K*(v-w)^2) :
    a ≤ b ∧ b-a ≤ 2*K*(w-v) := by
  have pos := sub_pos.mpr lt
  constructor
  · apply le_of_mul_le_mul_right _ pos
    linarith only [lo,hi]
  · apply le_of_mul_le_mul_right _ pos
    linarith only [left,right]

theorem orientation (a b c x y : ℝ) (hc : 0 < c)
    (unit : a^2+b^2+c^2=1) :
    let m := -(a+b*x)/c
    let n := -(a+b*y)/c
    (b*n-c*y) + x*(c-a*n) + m*(a*y-b) = (x-y)/c := by
  dsimp
  field_simp
  linear_combination (x-y)*unit

theorem chordCoefficient (p q k r : ℝ) :
    2*(2*r*p+k*r^3/3) - 2*r*((p-q*r+k*r^2/2)+(p+q*r+k*r^2/2)) =
      -(4:ℝ)/3*k*r^3 := by
  ring

theorem strictChord (v I : ℝ) (identity : I = (1-v)/2) (neg : I < 0) :
    1 < v := by
  linarith only [identity,neg]

#print axioms sample
#print axioms transverse
#print axioms integrateParts
#print axioms monotoneGap
#print axioms quotient
#print axioms propagate
#print axioms exponentFirst
#print axioms exponentSecond
#print axioms exponentGap
#print axioms coneSlope
#print axioms orientation
#print axioms chordCoefficient
#print axioms strictChord

end OrourkeSofa.ParabolaContacts

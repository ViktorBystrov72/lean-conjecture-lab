import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Scalar checks for the single contact displacement test

The hypotheses on the arc, the support estimates and the analytic
arguments are in POWER_CONTACT.md.
-/

namespace OrourkeSofa.PowerContact

theorem secondSample (s J h Y j v : ℝ) :
    (s - J)*j - (v + Y)*h + v*h = s*j - Y*h - J*j := by
  ring

theorem sampleBound (e X j I H α : ℝ)
    (he : 0 ≤ e) (hint : H ≤ (1+α/2)*I) :
    e*(X*j-(2+α/2)*I) ≤ X*(e*j)-e*I-e*H := by
  linarith only [mul_le_mul_of_nonneg_left hint he]

theorem propagation (b B A j I z E k : ℝ)
    (hb : 0 < b) (ha : 0 < A) (hab : A ≤ B) (hk : 0 < k)
    (he : 0 ≤ E) (point : b*j-k*I ≤ E)
    (growth : I/B ≤ z+E/(k*A)) :
    j/(B/b) ≤ k*z+2*E/A := by
  have hB := ha.trans_le hab
  have small : E/B ≤ E/A := div_le_div_of_nonneg_left he ha hab
  have cmp : b*j/B-k*(I/B) ≤ E/B := by
    rw [← mul_div_assoc, ← sub_div]
    exact div_le_div_of_nonneg_right point hB.le
  have step : k*(I/B) ≤ k*z+E/A := by
    calc
      _ ≤ k*(z+E/(k*A)) := mul_le_mul_of_nonneg_left growth hk.le
      _ = _ := by field_simp
  rw [show j/(B/b) = b*j/B by field_simp, show 2*E/A = 2*(E/A) by ring]
  linarith only [small,cmp,step]

theorem powers (α β : ℝ) (ha : 0 < α) (hab : α ≤ β) (hb : β < 1)
    (narrow : β-α ≤ α^3/10000) :
    α+5*(β-α/2) < 5*α ∧ 5*α < 32-10*(2+α/2) ∧
    α < 5*α/2 ∧ 5*α/2 < 32-5*(2+α/2) ∧ α+10*(1+β) < 21 := by
  have h := hab.trans_lt hb
  have sq : α*α ≤ α := by nlinarith
  have cube : α^3 ≤ α := by nlinarith [mul_le_mul_of_nonneg_right sq ha.le]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem scales (α : ℝ) (ha : 0 < α) (hb : α < 1) :
    32 < 40/α ∧ (40/α)*(1+α) = 40/α+40 ∧
    40/α+40 < (10000/α)/45 ∧ 40/α < (10000/α)/2 ∧
    22 < 20000/α^2-10000/α := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ ha]
    linarith
  · field_simp
  · field_simp
    linarith
  · field_simp
    norm_num
  · field_simp
    nlinarith

theorem rootError (d W : ℝ) :
    W*d^40 = (W*d^18)*d^22 := by ring

theorem horizontal (J c u v : ℝ)
    (width : -c/2 ≤ u) (sample : c ≤ J) (secant : v ≤ -J) :
    c/2 ≤ u-v := by
  linarith only [width,sample,secant]

theorem stepCost (a D w B K F u : ℝ) (ha : 0 < a)
    (step : w ≤ D) (rise : a*D ≤ F) (telescoped : -B ≤ u)
    (gap : B < a*w) (increments : F+u ≤ K) : 0 < K := by
  linarith only [mul_le_mul_of_nonneg_left step ha.le,rise,telescoped,gap,increments]

#print axioms secondSample
#print axioms sampleBound
#print axioms propagation
#print axioms powers
#print axioms scales
#print axioms rootError
#print axioms horizontal
#print axioms stepCost

end OrourkeSofa.PowerContact

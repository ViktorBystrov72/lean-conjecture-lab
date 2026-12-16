import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Algebraic steps in the diameter and continuous-transfer proofs. -/

namespace OrourkeSofa.Separation

theorem critical_diameter_sq (a c x y : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hunit : a^2 + c^2 = 1) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ 1+a+Real.sqrt (2+2*a^2)) (hy : y ≤ 3+a+c) :
    x^2+y^2+1 < 36 := by
  have hsq := Real.sq_sqrt (show 0 ≤ 2+2*a^2 by nlinarith [sq_nonneg a])
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg c]
  by_cases h : a ≤ 19/20
  · have hs : Real.sqrt (2+2*a^2) < 49/25 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 19/20+a by linarith)]
    have hx' : x ≤ 391/100 := by linarith
    have hy' : y ≤ 883/200 := by nlinarith [sq_nonneg (a-c), sq_nonneg (a+c-283/200)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 391/100+x by linarith),
      mul_nonneg (sub_nonneg.mpr hy') (show 0 ≤ 883/200+y by linarith)]
  · have hc' : c < 313/1000 := by
      nlinarith [mul_nonneg (show 0 ≤ a-19/20 by linarith) (show 0 ≤ a+19/20 by linarith)]
    have hs : Real.sqrt (2+2*a^2) ≤ 2 := by nlinarith [sq_nonneg c]
    have hx' : x ≤ 4 := by linarith
    have hy' : y ≤ 4313/1000 := by linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ 4+x by linarith),
      mul_nonneg (sub_nonneg.mpr hy') (show 0 ≤ 4313/1000+y by linarith)]

/-- A pose lying in the interpolation region maps to another central pose.
No condition on the relative order of the two corridor lengths is used. -/
theorem shifted_middle (a d m m' : ℝ) (hm : d < m) (hm' : d < m')
    (hl : 1 < a) (hu : a < 1+m-d) :
    let a' := a + (m'-m)*((a-1)/(m-d))
    1 < a' ∧ a'+d < 1+m' := by
  dsimp
  have hmd : 0 < m-d := sub_pos.mpr hm
  have ratio : 0 < (m'-d)/(m-d) := div_pos (sub_pos.mpr hm') hmd
  have eq : a + (m'-m)*((a-1)/(m-d)) = 1+(a-1)*((m'-d)/(m-d)) := by
    field_simp
    ring
  rw [eq]
  constructor
  · linarith [mul_pos (sub_pos.mpr hl) ratio]
  · have prod := mul_lt_mul_of_pos_right (show a-1 < m-d by linarith) ratio
    have cancel : (m-d)*((m'-d)/(m-d)) = m'-d := by
      field_simp
    linarith

#print axioms critical_diameter_sq
#print axioms shifted_middle

end OrourkeSofa.Separation

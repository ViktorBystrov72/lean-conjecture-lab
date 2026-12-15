import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Scalar inequalities for TUBE_AXES.md. The strip intersection formula
and the compact connected trace are geometric inputs.
-/

namespace OrourkeSofa.TubeAxes

theorem density (c d : ℝ) (c0 : 0 ≤ c) (d0 : 0 ≤ d) (order : d ≤ c)
    (unit : c^2 + d^2 = 1) : c-d/3 ≤ c^2 := by
  have half : (1:ℝ)/2 ≤ c := by nlinarith [mul_self_le_mul_self d0 order]
  have top : c ≤ 1 := by nlinarith [sq_nonneg d]
  have poly : 0 ≤ 1+c-9*c^2*(1-c) := by
    linarith only [half, mul_nonneg (sq_nonneg (3*c-2)) (show 0 ≤ c+1/3 by linarith)]
  have sq : (3*c*(1-c))^2 ≤ d^2 := by
    linarith only [unit,mul_nonneg poly (sub_nonneg.mpr top)]
  nlinarith [mul_nonneg c0 (sub_nonneg.mpr top)]

theorem reciprocal (v p : ℝ) (vol : 19294/10000 < v) (id : p*v = 1) :
    p < 519/1000 := by
  by_contra! h
  linarith only [id,vol,mul_le_mul_of_nonneg_right h (show 0 ≤ v by linarith)]

theorem orientation (p k x : ℝ) (ps : 0 ≤ p) (hi : p < 519/1000)
    (unit : k^2 + p^2 = 1) (ks : 0 ≤ k)
    (bound : k^2-p^2 ≤ x) (sine : 1-x^2 ≤ p^2) : 854/1000 < k ∧ k ≤ x := by
  have h : p^2 < (519/1000:ℝ)^2 := by nlinarith
  have pos : 0 < x := by linarith
  constructor <;> nlinarith

theorem opposite (p x y z : ℝ) (ps : 0 ≤ p) (hi : p < 519/1000)
    (unit : x^2+y^2+z^2=1) (slab : z^2 ≤ p^2)
    (terminal : x*y < 0 → x^2 ≤ p^2 ∨ y^2 ≤ p^2) : x+y ≠ 0 := by
  intro bad
  have h : p^2 < (519/1000:ℝ)^2 := by nlinarith
  have eq : x^2 = y^2 := by linarith only [congrArg (fun t : ℝ => t*(x-y)) bad]
  have neg : x*y < 0 := by nlinarith [sq_nonneg (x+y)]
  rcases terminal neg with le | le <;> linarith

theorem reference (p k z x y : ℝ) (hs : p < k) (up : |x| ≤ p)
    (vp : |z| ≤ p) (axial : k ≤ |y|) : (0 < x+y ↔ 0 < y+z) := by
  obtain ⟨a,b⟩ := abs_le.mp up
  obtain ⟨c,d⟩ := abs_le.mp vp
  rcases le_abs.mp axial with e | e <;> constructor <;> intro h <;> linarith

theorem ratio (x y t : ℝ) (sign : 0 < x+y) (s : 0 < t) (eq : y = t*x) :
    0 < x ∧ 0 < y := by
  have h : 0 < x := by
    by_contra! le
    linarith [mul_nonpos_of_nonneg_of_nonpos s.le le]
  exact ⟨h,eq ▸ mul_pos s h⟩

theorem exclusive (v a r : ℝ) (vol : 19294/10000 < v)
    (ar : a*r ≤ 1) (r0 : 0 ≤ r) (ang : 1/2 ≤ r^2) : 515/1000 < v-a := by
  have s : 7071/10000 < r := by nlinarith
  by_contra! h
  linarith only [ar, vol, s, mul_le_mul_of_nonneg_right (show 14144/10000 ≤ a by linarith) r0]

#print axioms density
#print axioms reciprocal
#print axioms orientation
#print axioms opposite
#print axioms reference
#print axioms ratio
#print axioms exclusive

end OrourkeSofa.TubeAxes

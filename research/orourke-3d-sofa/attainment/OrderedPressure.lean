import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing loads in the order of the height test

Local inequalities for ORDERED_PRESSURE.md and OUTER_HEIGHTS.md.
The coordinates in the first lemma are increments.
-/

namespace OrourkeSofa.OrderedPressure

/-- With x = y + e, either inner comparison controls the change
in the affine bound at the intermediate height. -/
theorem ordered (y e L c a z : ℝ) (hy : 0 ≤ y) (hL : 0 ≤ L)
    (small : L ≤ c)
    (high : e ≤ 0 → a ≤ -(2*c))
    (low : 0 < e → 2*c ≤ a)
    (cmp : a*e - L*|y+e| ≤ z) :
    c*|e| ≤ z + L*y := by
  have err := mul_le_mul_of_nonneg_left (abs_add_le y e) hL
  rw [abs_of_nonneg hy] at err
  rcases le_or_gt e 0 with he | he
  · rw [abs_of_nonpos he] at err ⊢
    linarith only [err, cmp, mul_le_mul_of_nonpos_right (high he) he,
      mul_le_mul_of_nonpos_right small he]
  · rw [abs_of_pos he] at err ⊢
    linarith only [err, cmp, mul_le_mul_of_nonneg_right (low he) he.le,
      mul_le_mul_of_nonneg_right small he.le]

/-- A comparison with the highest inner point forces a larger tilt
at the earlier probe. A nonpositive tilt change has the wrong sign. -/
theorem earlier (h e a b E : ℝ) (ha : 0 < a)
    (small : b*|e| + E < a*h)
    (cmp : e ≤ 0 → a*(h-e) ≤ b*|e| + E) : 0 < e := by
  by_contra! bad
  exact (not_lt_of_ge (calc
    a*h ≤ a*(h-e) := mul_le_mul_of_nonneg_left (by linarith) ha.le
    _ ≤ _ := cmp bad)) small

/-- Averaging the support comparison once the sign is known. -/
theorem decrease (D h e g A E c : ℝ) (hh : 0 < h) (he : 0 ≤ e)
    (g₀ : 2*c*h ≤ g) (g₁ : g + c ≤ A) (err : E ≤ c*h^2)
    (cmp : D ≤ g*(-h+e) - A*e + E) :
    c*h^2 + c*|e| ≤ -D := by
  rw [abs_of_nonneg he]
  linarith only [cmp, err, mul_le_mul_of_nonneg_right g₀ hh.le,
    mul_le_mul_of_nonneg_right g₁ he]

/-- Of the two comparisons in a chosen interval, one is at least
a quarter radius away in the original horizontal coordinate. -/
theorem separate (h y x l : ℝ) (hh : 0 ≤ h)
    (tilt₀ : |x-y| ≤ h/8) (tilt₁ : |l+h| ≤ h/8) :
    h/4 ≤ x-l ∨ h/4 ≤ -x := by
  rcases le_total (-h/2) y with left | right
  · left
    linarith only [hh, left, (abs_le.mp tilt₀).1, (abs_le.mp tilt₁).2]
  · right
    linarith only [hh, right, (abs_le.mp tilt₀).2]

/-- A one-sided bound and a bound on the signed mean together
bound the mean absolute displacement of a finite law. -/
theorem one_side {ι : Type*} (s : Finset ι) (w g : ι → ℝ) (b : ℝ)
    (pos : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    (mean : |∑ i ∈ s, w i * g i| ≤ b)
    (side : (∀ i ∈ s, g i ≤ b) ∨ (∀ i ∈ s, -b ≤ g i)) :
    ∑ i ∈ s, w i * |g i| ≤ 3*b := by
  have hb := (abs_nonneg _).trans mean
  rcases side with upper | lower
  · calc
      _ ≤ ∑ i ∈ s, (w i * (2*b) - w i * g i) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← mul_sub]
        apply mul_le_mul_of_nonneg_left _ (pos i hi)
        rw [abs_le]
        constructor <;> linarith only [upper i hi, hb]
      _ ≤ _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mass]
        linarith only [(abs_le.mp mean).1]
  · calc
      _ ≤ ∑ i ∈ s, (w i * (2*b) + w i * g i) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (pos i hi)
        rw [abs_le]
        constructor <;> linarith only [lower i hi, hb]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, mass]
        linarith only [(abs_le.mp mean).2]

/-- Two selected intervals on one side of a common point cannot
have decreasing radii in order of selection. -/
theorem overlap (q i j r s : ℝ) (ip : q ≤ i) (jp : q ≤ j)
    (inside : i-q ≤ r) (later : j-q ≤ s) (newCenter : r < |i-j|) :
    r < s := by
  rcases le_total i j with a | a
  · rw [abs_of_nonpos (sub_nonpos.mpr a)] at newCenter
    linarith only [ip, later, newCenter]
  · rw [abs_of_nonneg (sub_nonneg.mpr a)] at newCenter
    linarith only [jp, inside, newCenter]

/-- The crossing comparison at a scale with large relative height. -/
theorem absorb (r T m K C : ℝ) (pr : 0 < r)
    (small : C*T^2*K ≤ 1/2)
    (area : r^2 ≤ C*T^2*r*(m+K*r)) : r ≤ 2*C*T^2*m := by
  apply le_of_mul_le_mul_right _ pr
  linarith only [area, mul_le_mul_of_nonneg_right small (sq_nonneg r)]

#print axioms ordered
#print axioms earlier
#print axioms decrease
#print axioms separate
#print axioms one_side
#print axioms overlap
#print axioms absorb

end OrourkeSofa.OrderedPressure

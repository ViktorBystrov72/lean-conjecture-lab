import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A finite comparison at a maximizing scale

The scale invariant quantity is I(R) / R^3 - ‖w(R)‖^2 / R^4.
On the right of a maximizing scale, a bound on the cost of
connecting two endpoints forces a lower bound on I(1).
The argument uses no first variation or differentiability.
-/

namespace OrourkeSofa.ScaleComparison

variable {H : Type*} [SeminormedAddCommGroup H]

lemma weighted_triangle (x y : H) (h : ℝ) (hp : 0 < h) (hs : h < 1) :
    ‖y‖^2 / (1+h) ≤ ‖y-x‖^2 / (2*h) + ‖x‖^2 / (1-h) := by
  have p : 0 < 1-h := sub_pos.mpr hs
  have a : ‖y‖ ≤ ‖y-x‖ + ‖x‖ := by simpa using norm_add_le (y-x) x
  have b := pow_le_pow_left₀ (norm_nonneg _) a 2
  apply le_trans (div_le_div_of_nonneg_right b (by positivity : (0:ℝ) ≤ 1+h))
  field_simp
  nlinarith only [sq_nonneg ((1-h)*‖y-x‖ - 2*h*‖x‖)]

lemma step {I J X Y D h : ℝ} (hp : 0 < h) (hs : h < 1)
    (connection : I + D / (2*h) ≤ J)
    (triangle : Y / (1+h) ≤ D / (2*h) + X / (1-h))
    (maximal : J / (1+h)^3 - Y / (1+h)^4 ≤ I - X) :
    (2-2*h^2-h^3)*X ≤ (3-2*h^2-h^3)*I := by
  have one : 0 < 1+h := by positivity
  have p : 0 < 1-h := sub_pos.mpr hs
  have t := mul_le_mul_of_nonneg_left maximal (pow_pos one 3).le
  rw [mul_sub, mul_div_cancel₀ _ (pow_pos one 3).ne',
      show (1+h)^3*(Y/(1+h)^4) = Y/(1+h) by field_simp] at t
  have u : I - X/(1-h) ≤ (1+h)^3*(I-X) := by linarith only [connection, triangle, t]
  have v := mul_le_mul_of_nonneg_left u p.le
  rw [mul_sub, mul_div_cancel₀ _ p.ne'] at v
  apply le_of_mul_le_mul_left _ hp
  linarith only [v]

/-- The energy on the first unit interval is at least that of
the quadratic curve to the same endpoint at a maximizing scale. -/
theorem quadratic_bound (w : ℝ → H) (I : ℝ → ℝ) (hn : 0 ≤ I 1)
    (connect : ∀ h : ℝ, 0 < h → h < 1 →
      I 1 + ‖w (1+h) - w 1‖^2 / (2*h) ≤ I (1+h))
    (maximal : ∀ h : ℝ, 0 < h → h < 1 →
      I (1+h) / (1+h)^3 - ‖w (1+h)‖^2 / (1+h)^4 ≤ I 1 - ‖w 1‖^2) :
    2*‖w 1‖^2 ≤ 3*I 1 := by
  by_contra! bad
  let X := ‖w 1‖^2
  have xp : 0 < X := by unfold X; linarith
  let h := (2*X - 3*I 1) / (4*X)
  have hp : 0 < h := div_pos (by unfold X; linarith) (by positivity)
  have eq : h*(4*X) = 2*X - 3*I 1 := div_mul_cancel₀ _ (by positivity)
  have hs : h < 1 := (div_lt_iff₀ (by positivity : 0 < 4*X)).mpr (by linarith)
  have bnd : (2-2*h^2-h^3)*X ≤ (3-2*h^2-h^3)*I 1 :=
    step hp hs (connect h hp hs) (weighted_triangle (w 1) (w (1+h)) h hp hs) (maximal h hp hs)
  have small : 2*h^2 + h^3 < 4*h := by
    nlinarith only [hp, mul_lt_mul_of_pos_left hs hp, mul_lt_mul_of_pos_left hs (sq_pos_of_pos hp)]
  have pos : 0 ≤ 2*h^2 + h^3 := by positivity
  nlinarith only [eq, bnd, mul_lt_mul_of_pos_right small xp, mul_nonneg pos hn]

/-- Releasing a nonzero orthogonal component and using its chord
would make the quadratic comparison strict. -/
theorem no_release (w : ℝ → H) (I : ℝ → ℝ) (hn : 0 ≤ I 1)
    (connect : ∀ h : ℝ, 0 < h → h < 1 →
      I 1 + ‖w (1+h) - w 1‖^2 / (2*h) ≤ I (1+h))
    (maximal : ∀ h : ℝ, 0 < h → h < 1 →
      I (1+h) / (1+h)^3 - ‖w (1+h)‖^2 / (1+h)^4 ≤ I 1 - ‖w 1‖^2)
    (b : ℝ) (hb : 0 < b) (trial : I 1 ≤ 2*‖w 1‖^2/3 - b^2/6) : False := by
  nlinarith only [trial, quadratic_bound w I hn connect maximal, sq_pos_of_pos hb]

#print axioms no_release

end OrourkeSofa.ScaleComparison

module

public import ConjectureLab.CollatzCurveRatio
public import ConjectureLab.CollatzCycleRowJoint
public import ConjectureLab.CollatzGoodWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# From irrationality exponent two to uniform log gap estimates

An exponent strictly above the irrationality exponent allows
only finitely many good denominators. This gives one threshold for all numerators and
either sign of the two-logarithm form.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CurveBounds

noncomputable section

open Periods Filter

theorem log_three : 1 < Real.log 3 := by
  have lt : Real.exp 2 < Real.exp (2*Real.log 3) := by
    rw [two_mul,Real.exp_add,Real.exp_log (by norm_num)]
    exact CycleRows.exp_bound.trans (by norm_num)
  linarith only [Real.exp_lt_exp.mp lt]

theorem expo_le {x w : ℝ}
    (h : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      x ≠ m / q ∧ |x - m / q| < q ^ (-w)) : (w : EReal) ≤ exponent x :=
  le_iSup_of_le w (le_iSup_of_le h le_rfl)

theorem outside {w : ℝ} (hw : exponent alpha < (w : EReal)) :
    ∀ᶠ q : ℕ in atTop, ∀ m : ℤ, (q : ℝ)^(-w) ≤ |alpha - m / q| := by
  have ex : ¬ ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
      alpha ≠ m / q ∧ |alpha - m / q| < q ^ (-w) := by
    intro bad
    exact hw.not_ge (expo_le bad)
  filter_upwards [not_frequently.mp ex] with q a
  intro m
  refine le_of_not_gt fun g => a ⟨m,?_,g⟩
  simpa only [Int.cast_natCast] using alpha_irrational.ne_rational m (q:ℤ)

theorem gap_distance {p : ℕ} (pp : 0 < p) (u : ℕ) :
    |gap p u| = Real.log 3 * p * |alpha - u / p| := by
  have a : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have eq : gap p u = Real.log 3 * p * (alpha - u / p) := by
    rw [gap,alpha]
    field_simp
  rw [eq,abs_mul,abs_of_pos (by positivity : (0:ℝ) < Real.log 3 * p)]

theorem gap_lower {δ : ℝ} (hd : exponent alpha < ((2+δ : ℝ) : EReal)) :
    ∀ᶠ p : ℕ in atTop, ∀ u : ℕ, 1 ≤ (p:ℝ)^(1+δ) * |gap p u| := by
  filter_upwards [outside hd,eventually_gt_atTop 0] with p l pp
  intro u
  have low := l (u:ℤ)
  rw [Int.cast_natCast] at low
  have pc : (0:ℝ) < p := by exact_mod_cast pp
  have e : (p:ℝ)^(1+δ) * p = (p:ℝ)^(2+δ) := by
    rw [show (2:ℝ)+δ=1+δ+1 by ring,Real.rpow_add pc (1+δ) 1,Real.rpow_one]
  rw [gap_distance pp u]
  calc
    _ ≤ Real.log 3 := log_three.le
    _ = (p:ℝ)^(1+δ) * (Real.log 3 * p * (p:ℝ)^(-(2+δ))) := by
      rw [Real.rpow_neg pc.le,show (p:ℝ)^(2+δ) = (p:ℝ)^(1+δ) * p from e.symm]
      field_simp
    _ ≤ _ := by gcongr

theorem Sharp.below (h : Sharp) {δ : ℝ} (hd : 0 < δ) :
    exponent alpha < ((2+δ : ℝ) : EReal) := by
  rw [show exponent alpha = ((2:ℝ) : EReal) from h,EReal.coe_lt_coe_iff]
  linarith

theorem Sharp.gap_lower (h : Sharp) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p : ℕ in atTop, ∀ u : ℕ, 1 ≤ (p:ℝ)^(1+δ) * |gap p u| :=
  CurveBounds.gap_lower (h.below hd)

end
end CurveBounds
end ConjectureLab.Collatz

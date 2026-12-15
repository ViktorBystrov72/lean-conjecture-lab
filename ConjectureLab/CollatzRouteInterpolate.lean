module

public import ConjectureLab.CollatzRouteRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation of two finite averages with a moment bound
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

variable {α β θ η : ℝ}

theorem normalized {x y z u : ℝ}
    (ha : 0 ≤ α) (hb : 0 ≤ β) (ht : 0 ≤ θ) (he : β + θ = η) (hw : α + η ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hu : 0 < u) :
    x^α * y^β * z^θ / u^η ≤ α*x + (β*y + θ*z)/u + (1-(α+η)) := by
  have h := geom_mean_le_arith_mean4_weighted ha hb ht (sub_nonneg.mpr hw)
    hx (div_nonneg hy hu.le) (div_nonneg hz hu.le) (show (0:ℝ) ≤ 1 by norm_num)
    (by linarith)
  rw [one_rpow,mul_one,mul_one,div_rpow hy hu.le,div_rpow hz hu.le,
    ← mul_div_assoc (x^α),div_mul_div_comm,← rpow_add hu,he] at h
  rw [add_div,mul_div_assoc β,mul_div_assoc θ,← add_assoc]
  exact h

theorem interpolation {ι : Type} {s : Finset ι} (hs : s.Nonempty)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (ht : 0 ≤ θ) (he : β + θ = η) (hw : α + η ≤ 1)
    {X Y Z F : ι → ℝ} {u : ℝ}
    (hx : ∀ i ∈ s, 0 ≤ X i) (hy : ∀ i ∈ s, 0 ≤ Y i) (hz : ∀ i ∈ s, 0 ≤ Z i)
    (hu : 0 < u) (px : (𝔼 i ∈ s, X i) ≤ 1)
    (pay : β*(𝔼 i ∈ s, Y i) + θ*(𝔼 i ∈ s, Z i) = η*u)
    (hf : ∀ i ∈ s, F i ≤ X i^α * Y i^β * Z i^θ) :
    (𝔼 i ∈ s, F i) ≤ u^η := by
  apply (div_le_one (rpow_pos_of_pos hu η)).mp
  rw [expect_div]
  calc
    _ ≤ 𝔼 i ∈ s, (α*X i + (β*Y i + θ*Z i)/u + (1-(α+η))) := by
      apply expect_le_expect
      intro i hi
      exact (div_le_div_of_nonneg_right (hf i hi) (by positivity)).trans
        (normalized ha hb ht he hw (hx i hi) (hy i hi) (hz i hi) hu)
    _ ≤ 1 := by
      rw [expect_add_distrib,expect_add_distrib,← mul_expect,← expect_div,
        expect_add_distrib,← mul_expect,← mul_expect,pay,mul_div_cancel_right₀ _ hu.ne',
        expect_const hs]
      linarith only [mul_le_mul_of_nonneg_left px ha]

end
end ConjectureLab.Collatz.Route

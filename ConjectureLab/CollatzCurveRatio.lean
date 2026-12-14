module

public import ConjectureLab.CollatzCurvePath
public import ConjectureLab.LogTwoThreeCertificate
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Specializing a curve period estimate to the ratio of two logarithms

The required input is stated explicitly. A single differential
on a smooth curve suffices for the field membership. No external
assertion about irrationality exponents is added as an axiom.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CurveBounds

noncomputable section

open KaehlerDifferential Filter

local notation "K" => algebraicClosure ℚ ℂ

/-- The part of the period field construction used here. Each
single differential f dg on a global C¹ path is allowed. -/
def ContainsIntegrals (L : IntermediateField K ℂ) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra K A] [Algebra.Smooth K A],
    Module.rankAtStalk (R := A) Ω[A⁄K] = 1 →
    ∀ c : ℝ → A →ₐ[K] ℂ, (∀ f, ContDiff ℝ 1 (fun s => c s f)) →
      (∀ f, c 0 f ∈ K) → (∀ f, c 1 f ∈ K) →
      ∀ f g, (∫ t in (0 : ℝ)..1, c t f * deriv (fun s => c s g) t) ∈ L

theorem log_mem {L : IntermediateField K ℂ} (h : ContainsIntegrals L)
    {a : ℝ} (pa : 0 < a) (ma : (a : ℂ) ∈ K) : (Real.log a : ℂ) ∈ L := by
  have := smooth_line
  rw [← log_integral]
  exact h Line rank_line (path a) (path_smooth a) (start a) (finish pa ma) recip coord

def alpha : ℝ := Real.log 2 / Real.log 3

theorem alpha_mem {L : IntermediateField K ℂ} (h : ContainsIntegrals L) : (alpha : ℂ) ∈ L := by
  rw [alpha,Complex.ofReal_div]
  apply L.div_mem
  · exact log_mem h (by norm_num) (by simp)
  · exact log_mem h (by norm_num) (by simp)

theorem alpha_pos : 0 < alpha := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem alpha_irrational : Irrational alpha := by
  rintro ⟨q,e⟩
  have d : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  rw [Rat.cast_def,div_eq_iff d.ne'] at e
  have m : 0 ≤ q.num := by
    have l : (0:ℝ) < q.num := e.symm ▸ mul_pos alpha_pos d
    exact_mod_cast l.le
  have z : (q.num.toNat:ℝ) = alpha * q.den := by
    rw [← e,← Int.cast_natCast,Int.toNat_of_nonneg m]
  have r := LogTwoThree.uniform_bound q.den_pos q.num.toNat
  have t : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [LogTwoThree.diff,z,alpha,mul_right_comm (Real.log 2 / Real.log 3),
    div_mul_cancel₀ _ t.ne',mul_comm (Real.log 2),sub_self,abs_zero,mul_zero] at r
  norm_num at r

/-- Convention used by the curve period approximation theorem. -/
def exponent (x : ℝ) : EReal :=
  ⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ m : ℤ,
    x ≠ m / q ∧ |x - m / q| < q ^ (-w)), (w : EReal)

/-- Explicit hypothesis for the conditional results in this namespace. -/
def Sharp : Prop := exponent alpha = 2

theorem sharp_of_curve_estimate {L : IntermediateField K ℂ}
    (mem : ContainsIntegrals L)
    (estimate : ∀ x : ℝ, (x : ℂ) ∈ L → Irrational x → exponent x = 2) :
    Sharp := estimate alpha (alpha_mem mem) alpha_irrational

end
end CurveBounds
end ConjectureLab.Collatz

module

public import ConjectureLab.CollatzPositionExample
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A finite differencing inequality for complex averages

After averaging over H auxiliary shifts, the diagonal costs 1/H.
Each off-diagonal term is bounded by a common upper bound on
the corresponding correlation.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Mixing
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

open Positions Frontier

variable {ι κ : Type} {s : Finset ι} {t : Finset κ} {H : ℕ} {B : ℝ}

theorem norm_mean (s : Finset ι) (f : ι → ℂ) :
    ‖𝔼 i ∈ s, f i‖ ≤ 𝔼 i ∈ s, ‖f i‖ := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem square_mean (hs : s.Nonempty) (f : ι → ℂ) :
    ‖𝔼 i ∈ s, f i‖ ^ 2 ≤ 𝔼 i ∈ s, ‖f i‖ ^ 2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_mean s f) 2).trans
  simpa only [mul_one, one_pow, expect_const hs] using
    expect_mul_sq_le_sq_mul_sq s (fun i => ‖f i‖) (fun _ => 1)

theorem mean_conj (t : Finset κ) (f : κ → ℂ) :
    conj (𝔼 i ∈ t, f i) = 𝔼 i ∈ t, conj (f i) := by
  simp only [expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]

theorem average_square (s : Finset ι) (t : Finset κ) (f : ι → κ → ℂ) :
    ((𝔼 i ∈ s, ‖𝔼 j ∈ t, f i j‖ ^ 2 : ℝ) : ℂ) =
      𝔼 j ∈ t, 𝔼 k ∈ t, 𝔼 i ∈ s, f i j * conj (f i k) := by
  have g (a : ι → ℝ) : ((𝔼 i ∈ s, a i : ℝ) : ℂ) = 𝔼 i ∈ s, (a i : ℂ) := by
    simp only [expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
  rw [g]
  simp_rw [Complex.ofReal_pow,← Complex.mul_conj',mean_conj,expect_mul_expect]
  rw [expect_comm s t]
  exact expect_congr rfl (fun j _ => expect_comm s t _)

theorem diagonal (p : 0 < H) (f : ℕ → ℂ) (i : ℕ) (hi : i ∈ range H)
    (hb : 0 ≤ B) (a : ‖f i‖ ≤ 1)
    (b : ∀ j ∈ range H, i ≠ j → ‖f j‖ ≤ B) :
    ‖𝔼 j ∈ range H, f j‖ ≤ 1/(H:ℝ) + B := by
  apply (norm_mean _ _).trans
  have u : (𝔼 j ∈ range H, if i = j then (1:ℝ) else 0) = 1/(H:ℝ) := by
    rw [expect_eq_sum_div_card]
    simp [hi]
  have h : (range H).Nonempty := nonempty_range_iff.mpr p.ne'
  rw [← u,← expect_const h B,← expect_add_distrib]
  apply expect_le_expect
  intro j hj
  by_cases e : i=j
  · subst j
    simpa using a.trans (le_add_of_nonneg_right hb)
  simpa [e] using b j hj e

theorem differencing (hs : s.Nonempty) (p : 0 < H) (f : ι → ℕ → ℂ)
    (hb : 0 ≤ B) (unit : ∀ i ∈ s, ∀ j ∈ range H, ‖f i j‖ = 1)
    (off : ∀ j ∈ range H, ∀ k ∈ range H, j ≠ k →
      ‖𝔼 i ∈ s, f i j * conj (f i k)‖ ≤ B) :
    ‖𝔼 i ∈ s, 𝔼 j ∈ range H, f i j‖ ^ 2 ≤ 1/(H:ℝ) + B := by
  apply (square_mean hs _).trans
  have q : 0 ≤ 𝔼 i ∈ s, ‖𝔼 j ∈ range H, f i j‖ ^ 2 :=
    expect_nonneg (fun _ _ => sq_nonneg _)
  rw [← Real.norm_of_nonneg q,← Complex.norm_real,average_square]
  apply (norm_mean _ _).trans
  apply expect_le (nonempty_range_iff.mpr p.ne')
  intro j hj
  apply diagonal p _ j hj hb _ (off j hj)
  apply (norm_mean _ _).trans
  apply expect_le hs
  intro i hi
  simp only [norm_mul,Complex.norm_conj,unit i hi j hj,one_mul,le_refl]

end
end Mixing
end ConjectureLab.Collatz

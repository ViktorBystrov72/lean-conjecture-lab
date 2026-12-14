module

public import ConjectureLab.CollatzMarkerBand
public import ConjectureLab.LogTwoThreeCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Polynomial search bounds from two logarithms

The integer band has an explicit polynomial upper endpoint for all
positive binary lengths. The stronger finite logarithm certificate
gives a smaller exponent on its stated range.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Markers
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier

variable {p u : ℕ}

theorem gap_log (lo : 3^u < 2^p) :
    |LogTwoThree.diff p u| * (3:ℝ)^u ≤ gap p u := by
  have h : (3:ℝ)^u < 2^p := by exact_mod_cast lo
  have e : LogTwoThree.diff p u = Real.log ((2:ℝ)^p / 3^u) := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    rfl
  have pos : 0 < (2:ℝ)^p/3^u := by positivity
  have one : 1 ≤ (2:ℝ)^p/3^u := (one_le_div (by positivity)).mpr h.le
  rw [e,abs_of_nonneg (Real.log_nonneg one), gap,Nat.cast_sub lo.le]
  push_cast
  have b := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos pos)
    (show (0:ℝ) ≤ 3^u by positivity)
  rwa [sub_mul,div_mul_cancel₀ _ (by positivity),one_mul] at b

theorem polynomial_gap (pp : 0 < p) (lo : 3^u < 2^p) :
    3^u ≤ 16*p^15 * gap p u := by
  have b := mul_le_mul_of_nonneg_right (LogTwoThree.uniform_bound pp u)
    (show (0:ℝ) ≤ 3^u by positivity)
  rw [one_mul,mul_assoc] at b
  exact_mod_cast b.trans (mul_le_mul_of_nonneg_left (gap_log lo) (by positivity))

theorem finite_gap (pp : 0 < p) (hp : p < 2^2049) (lo : 3^u < 2^p) :
    (3^u)^2 ≤ 256*p^3 * (gap p u)^2 := by
  have b := mul_le_mul_of_nonneg_right (LogTwoThree.finite_bound pp hp u)
    (show (0:ℝ) ≤ (3^u)^2 by positivity)
  rw [one_mul,mul_assoc,← mul_pow] at b
  have g := pow_le_pow_left₀ (by positivity) (gap_log lo) 2
  exact_mod_cast b.trans (mul_le_mul_of_nonneg_left g (by positivity))

theorem binary_longer (lo : 3^u < 2^p) : u < p := by
  by_contra! le
  exact not_lt_of_ge ((Nat.pow_le_pow_right (by decide) le).trans
    (Nat.pow_le_pow_left (by decide) u)) lo

theorem cap_bound (lo : 3^u < 2^p) : cap p u ≤ 6*p^16 := by
  have lt := binary_longer lo
  have pp := Nat.zero_lt_of_lt lt
  have pg : 0 < gap p u := Nat.sub_pos_of_lt lo
  have core : 2^p ≤ 17*p^15*gap p u := by
    have e : gap p u + 3^u = 2^p := Nat.sub_add_cancel lo.le
    have pow : 1 ≤ p^15 := Nat.pow_pos pp
    nlinarith only [e,polynomial_gap pp lo,Nat.mul_le_mul_right (gap p u) pow]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3*gap p u by positivity)
  refine (Nat.div_mul_le_self _ _).trans ?_
  have b := Nat.mul_le_mul lt.le core
  nlinarith only [b,Nat.zero_le (p^16*gap p u)]

theorem finite_cap (lo : 3^u < 2^p) (hp : p < 2^2049) :
    (cap p u)^2 ≤ 33*p^5 := by
  have lt := binary_longer lo
  have pp := Nat.zero_lt_of_lt lt
  have pg : 0 < gap p u := Nat.sub_pos_of_lt lo
  have core : (2^p)^2 ≤ 289*p^3*(gap p u)^2 := by
    have e : gap p u + 3^u = 2^p := Nat.sub_add_cancel lo.le
    have pow : 1 ≤ p^3 := Nat.pow_pos pp
    rw [← e]
    nlinarith only [finite_gap pp hp lo,Nat.mul_le_mul_right ((gap p u)^2) pow,
      sq_nonneg ((3:ℤ)^u - 16*(gap p u : ℤ))]
  have d : cap p u * (3*gap p u) ≤ u*2^p := Nat.div_mul_le_self _ _
  have b := Nat.mul_le_mul (Nat.pow_le_pow_left lt.le 2) core
  have z := Nat.pow_le_pow_left d 2
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (3*gap p u)^2 by positivity)
  nlinarith only [b,z,Nat.zero_le (p^5*(gap p u)^2)]


end
end Markers
end ConjectureLab.Collatz

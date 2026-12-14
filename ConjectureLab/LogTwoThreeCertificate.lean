module

public import ConjectureLab.LogTwoThreeImproved
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.LogTwoThreeTable

/-!
# A stronger bound for every denominator below 2^2049

Each row handles a whole interval by a nonzero determinant.
The bound beyond the end of the table comes from the elementary
power estimate, so the final conclusion has no cutoff.
-/

@[expose] public section
namespace ConjectureLab
namespace LogTwoThree
open Finset

open Digits
variable {k i j p P U u cap : ℕ}

private theorem row_bound (h : checkRow k (binary k) i j P U = true) :
    P.Coprime U ∧ 2^j ≤ P ∧ P^2 ≤ 16*(2^i)^3 ∧
    (2:ℝ)^(j+1) * |diff P U| ≤ Real.log 2 := by
  unfold checkRow at h
  obtain ⟨cop,lo,ht,above,below⟩ := of_decide_eq_true h
  refine ⟨cop,lo,ht,?_⟩
  have top : (2:ℝ)^(j+1)*(P*2^k) ≤ 2^(j+1)*(U*(binary k:ℝ)) + 2^k := by
    exact_mod_cast above
  have bot : (2:ℝ)^(j+1)*(U*((binary k:ℝ)+2)) ≤ 2^(j+1)*(P*2^k) + 2^k := by
    exact_mod_cast below
  have pos := (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  obtain ⟨low,high⟩ := enclosure k
  have left := mul_le_mul_of_nonneg_left low
    (by positivity : (0:ℝ) ≤ 2^(j+1)*U)
  have right := mul_le_mul_of_nonneg_left high
    (by positivity : (0:ℝ) ≤ 2^(j+1)*U)
  rw [← abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^(j+1)), ← abs_mul, abs_le]
  unfold diff
  constructor
  · apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^k)
    linarith only [right,mul_le_mul_of_nonneg_right bot pos]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^k)
  linarith only [left,mul_le_mul_of_nonneg_right top pos]

theorem table_witness {rows : List (ℕ × ℕ × ℕ)}
    (h : checkTable k (binary k) cap i rows = true)
    (lo : 2^i ≤ p) (hi : p < 2^cap) :
    ∃ P U, P.Coprime U ∧ p < P ∧ P^2 ≤ 16*p^3 ∧
      (p:ℝ) * |diff P U| ≤ Real.log 2 / 2 := by
  induction rows generalizing i with
  | nil =>
    have last : cap ≤ i := by simpa only [checkTable,decide_eq_true_eq] using h
    exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide) last).trans lo) hi).elim
  | cons r rows ih =>
    obtain ⟨j,P,U⟩ := r
    simp only [checkTable,Bool.and_eq_true] at h
    rcases lt_or_ge p (2^j) with small | large
    · obtain ⟨cop,hp,ht,b⟩ := row_bound h.1
      refine ⟨P,U,cop,small.trans_le hp,ht.trans (by gcongr),?_⟩
      have ph : (p:ℝ) ≤ 2^j := by exact_mod_cast small.le
      rw [pow_succ] at b
      linarith only [b,mul_le_mul_of_nonneg_right ph (abs_nonneg (diff P U))]
    exact ih h.2 large


private theorem comparison (cop : P.Coprime U) (pos : 0 < p) (lt : p < P)
    (small : (p:ℝ) * |diff P U| ≤ Real.log 2 / 2) (u : ℕ) :
    1 ≤ 4*(P:ℝ) * |diff p u| := by
  have ne : p*U ≠ P*u := by
    intro eq
    have dv : P ∣ p := cop.dvd_of_dvd_mul_right (by rw [eq]; exact Nat.dvd_mul_right P u)
    exact not_le_of_gt lt (Nat.le_of_dvd pos dv)
  let z := (p:ℤ)*U - (P:ℤ)*u
  have nz : z ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne)
  have one : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs nz
  have identity : (z:ℝ)*Real.log 3 = P*diff p u - p*diff P U := by
    unfold z diff
    push_cast
    ring
  have lower : Real.log 2 ≤ |(z:ℝ)*Real.log 3| := by
    rw [abs_mul, abs_of_pos (Real.log_pos (by norm_num : (1:ℝ) < 3))]
    apply (Real.log_le_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) ≤ 3)).trans
    exact le_mul_of_one_le_left (Real.log_nonneg (by norm_num)) one
  rw [identity] at lower
  have upper := abs_sub ((P:ℝ)*diff p u) (p*diff P U)
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg P : (0:ℝ) ≤ P),
    abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ) ≤ p)] at upper
  linarith only [small,low_two,lower,upper]

/-- The table gives an effective exponent 3/2 throughout its range. -/
theorem finite_bound (pos : 0 < p) (hi : p < 2^2049) (u : ℕ) :
    1 ≤ 256*(p:ℝ)^3 * |diff p u|^2 := by
  obtain ⟨P,U,cop,lt,ht,small⟩ := table_witness checked_table pos hi
  have le := pow_le_pow_left₀ (by norm_num) (comparison cop pos lt small u) 2
  have bound : (P:ℝ)^2 ≤ 16*p^3 := by exact_mod_cast ht
  linarith only [le,mul_le_mul_of_nonneg_right bound (sq_nonneg |diff p u|)]

/-- One bound with a small constant for all positive p, including p = 1. -/
theorem uniform_bound (pos : 0 < p) (u : ℕ) :
    1 ≤ 16*(p:ℝ)^15 * |diff p u| := by
  rcases lt_or_ge p (2^2049) with small | large
  · have pp : (1:ℝ) ≤ p := by exact_mod_cast pos
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [one_pow,mul_pow,mul_pow,← pow_mul]
    apply (finite_bound pos small u).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show (16:ℝ)^2 = 256 by norm_num]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pp (by decide)) (by norm_num)
  have pbig : (2:ℝ)^(83*14) ≤ p := by
    apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 83*14 ≤ 2049)).trans
    have z := Nat.cast_le (α := ℝ) |>.mpr large
    rwa [Nat.cast_pow,Nat.cast_ofNat] at z
  apply (improved pos u).trans
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [mul_pow,← pow_mul]
  apply (mul_le_mul_of_nonneg_right pbig (by positivity : (0:ℝ) ≤ (p:ℝ)^14)).trans
  rw [← pow_succ']
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

end LogTwoThree
end ConjectureLab

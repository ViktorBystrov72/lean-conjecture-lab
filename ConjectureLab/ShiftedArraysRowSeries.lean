module

public import ConjectureLab.ShiftedArraysCutoff
public import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic.Ring

/-! # The generating function of a row of OEIS A250351

Forward differences control the polynomial part. Its first exceptional
coefficient fixes the degree of the numerator after the initial correction.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable
open Polynomial

/-- The series over positive widths. Its coefficient of degree zero is zero. -/
def rowSeries (n : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun k => if k = 0 then 0 else (count n k : ℤ)

namespace RowSeries
open scoped fwdDiff

private def samples (f : ℤ → ℤ) : PowerSeries ℤ := PowerSeries.mk fun i => f i

private theorem difference (f : ℤ → ℤ) :
    (1 - PowerSeries.X) * samples f =
      PowerSeries.C (f 0) + PowerSeries.X * samples (Δ_[1] f) := by
  rw [sub_mul, one_mul]
  apply PowerSeries.ext
  intro i
  cases i with
  | zero => simp [samples]
  | succ i =>
    simp only [map_sub, map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_C, zero_add, samples, PowerSeries.coeff_mk, fwdDiff,
      Nat.cast_add, Nat.cast_one]

private theorem denom_degree : (1 - X : ℤ[X]).natDegree = 1 := by
  rw [← natDegree_neg, neg_sub]
  simpa using natDegree_X_sub_C (1 : ℤ)

private theorem finite_differences {n : ℕ} {c : ℤ} {f : ℤ → ℤ}
    (h : (Δ_[1]^[n]) f = fun _ => c) :
    ∃ U : ℤ[X], (1 - PowerSeries.X : PowerSeries ℤ)^(n+1) * samples f = (U : PowerSeries ℤ) ∧
      U.natDegree ≤ n ∧ U.eval 1 = c := by
  induction n generalizing f with
  | zero =>
    change f = _ at h
    refine ⟨C c, ?_, by simp, by simp⟩
    rw [pow_one, difference, h, fwdDiff_const, coe_C]
    have hz : samples (fun _ => 0) = 0 := by ext; simp [samples]
    rw [hz, mul_zero, add_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    obtain ⟨U, he, hd, hv⟩ := ih h
    refine ⟨(1-X)^(n+1)*C (f 0) + X * U, ?_, ?_, ?_⟩
    · rw [pow_succ, mul_assoc, difference, coe_add, coe_mul, coe_mul, coe_pow,
        coe_sub, coe_one, coe_X, coe_C, ← he]
      ring
    · apply natDegree_add_le_of_degree_le
      · apply natDegree_mul_le.trans
        rw [natDegree_pow, denom_degree, natDegree_C]
        omega
      · apply natDegree_mul_le.trans
        rw [natDegree_X]
        omega
    · simp [hv]

private theorem polynomial_part (n : ℕ) :
    ∃ U : ℤ[X], (1 - PowerSeries.X : PowerSeries ℤ)^(n+1) * samples (rowPolynomial n).eval = (U : PowerSeries ℤ) ∧
      U.natDegree ≤ n ∧ U.eval 1 = n.factorial := by
  apply finite_differences
  obtain ⟨hm, hd⟩ := row_monic_degree n
  have h := (rowPolynomial n).fwdDiff_iter_degree_eq_factorial
  rw [hd, hm.leadingCoeff, one_smul, Pi.natCast_def] at h
  exact h

private def errors (n : ℕ) := rowSeries n - samples (rowPolynomial n).eval

private theorem error_zero (n k : ℕ) (hn : 3 ≤ n) (hk : n-3 < k) :
    PowerSeries.coeff k (errors n) = 0 := by
  have h : k ≠ 0 := by omega
  simp [errors, rowSeries, samples, h, count_eq_row n k (by omega)]

private theorem error_nonzero (n : ℕ) (hn : 3 ≤ n) :
    PowerSeries.coeff (n-3) (errors n) ≠ 0 := by
  obtain ⟨a, rfl⟩ : ∃ a, n = a+3 := ⟨n-3, by omega⟩
  have he := sharp_cutoff a
  simp only [errors, map_sub, samples, rowSeries, PowerSeries.coeff_mk, Nat.add_sub_cancel]
  split <;> omega

private theorem correction (n : ℕ) (hn : 3 ≤ n) :
    ∃ P : ℤ[X], errors n = (P : PowerSeries ℤ) ∧ P.natDegree = n-3 ∧ P ≠ 0 := by
  let P := PowerSeries.trunc (n-3+1) (errors n)
  have he : errors n = ↑P := by
    apply PowerSeries.ext
    intro i
    rw [coeff_coe, PowerSeries.coeff_trunc]
    split
    · rfl
    · exact error_zero n i hn (by omega)
  have hc := error_nonzero n hn
  rw [he, coeff_coe] at hc
  refine ⟨P, he, le_antisymm ?_ (le_natDegree_of_ne_zero hc), ?_⟩
  · exact Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _)
  · exact fun h => hc (by rw [h, coeff_zero])

end RowSeries

private theorem rational_coprime {n : ℕ} {V : ℤ[X]} (hv : V.eval 1 = n.factorial) :
    IsCoprime (V.map (Int.castRingHom ℚ)) ((1 - X : ℚ[X])^(n+1)) := by
  apply IsCoprime.pow_right
  rw [← neg_sub, ← show C (1 : ℚ) = (1 : ℚ[X]) from map_one _]
  apply IsCoprime.neg_right
  apply IsCoprime.symm
  rw [(irreducible_X_sub_C _).coprime_iff_not_dvd, dvd_iff_isRoot]
  change (V.map _).eval 1 ≠ 0
  have h := eval_map_apply (p := V) (Int.castRingHom ℚ) 1
  rw [map_one, hv, map_natCast] at h
  rw [h]
  exact_mod_cast Nat.factorial_ne_zero n

open RowSeries in
/-- Reduced rational form for every row, with the exact numerator degree. -/
theorem row_generating_function (n : ℕ) (hn : 3 ≤ n) :
    ∃ V : ℤ[X], (1 - PowerSeries.X : PowerSeries ℤ)^(n+1) * rowSeries n =
      (V : PowerSeries ℤ) ∧ V.natDegree = 2*n-2 ∧ V.eval 1 = n.factorial ∧
      IsCoprime (V.map (Int.castRingHom ℚ)) ((1 - X : ℚ[X])^(n+1)) := by
  obtain ⟨U, he, hd, hv⟩ := polynomial_part n
  obtain ⟨P, hp, hd', hp'⟩ := correction n hn
  let V := U + (1-X)^(n+1) * P
  have hv' : V.eval 1 = n.factorial := by simp [V, hv]
  refine ⟨V, ?_, ?_, hv', rational_coprime hv'⟩
  · have e := sub_eq_iff_eq_add.mp hp
    rw [e, mul_add, he, add_comm, coe_add, coe_mul, coe_pow, coe_sub, coe_one, coe_X]
  · have hne : (1-X : ℤ[X]) ≠ 0 := by
      intro h
      have hd := denom_degree
      rw [h, natDegree_zero] at hd
      contradiction
    have hdeg : ((1-X)^(n+1) * P).natDegree = 2*n-2 := by
      rw [natDegree_mul (pow_ne_zero _ hne) hp', natDegree_pow, denom_degree, hd']
      omega
    exact (natDegree_add_eq_right_of_natDegree_lt (hd.trans_lt (by omega))).trans hdeg

/-- The order n+1 finite difference first vanishes permanently at index 2n−1. -/
theorem row_recurrence_cutoff (n : ℕ) (hn : 3 ≤ n) :
    let g := (1 - PowerSeries.X : PowerSeries ℤ)^(n+1) * rowSeries n
    PowerSeries.coeff (2*n-2) g ≠ 0 ∧ ∀ k, 2*n-1 ≤ k → PowerSeries.coeff k g = 0 := by
  obtain ⟨V, he, hd, hv, _⟩ := row_generating_function n hn
  dsimp only
  rw [he, coeff_coe]
  constructor
  · rw [← hd, ← leadingCoeff]
    apply leadingCoeff_ne_zero.mpr
    intro h
    rw [h, eval_zero] at hv
    exact Nat.factorial_ne_zero n (by exact_mod_cast hv.symm)
  · intro k hk
    rw [coeff_coe]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-! ## Barker's generating functions in A250354 and A250355 -/

namespace RowSeries
open Certificate

private def differences (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, i => f i
  | r+1, 0 => differences f r 0
  | r+1, i+1 => differences f r (i+1) - differences f r i

private theorem coeff_difference (f : ℕ → ℤ) (S : PowerSeries ℤ)
    (h : ∀ i, PowerSeries.coeff i S = f i) (r i : ℕ) :
    PowerSeries.coeff i ((1 - PowerSeries.X : PowerSeries ℤ)^r * S) = differences f r i := by
  induction r generalizing i with
  | zero => simp [h, differences]
  | succ r ih =>
    rw [pow_succ', mul_assoc, sub_mul, one_mul, map_sub, ih]
    cases i with
    | zero => rw [PowerSeries.coeff_zero_X_mul, sub_zero, differences]
    | succ i => rw [PowerSeries.coeff_succ_X_mul, ih, differences]

/-- Numerator coefficients in order of increasing degree, followed by zeros. -/
def numerator (cs : List ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun i => cs[i]?.getD 0

private theorem verify {n : ℕ} (hn : 3 ≤ n) {f : ℕ → ℤ} (cs : List ℤ)
    (h : ∀ i, PowerSeries.coeff i (rowSeries n) = f i)
    (hl : cs.length = 2*n-1)
    (hc : ∀ i : Fin (2*n-1), differences f (n+1) i.val = cs[i.val]?.getD 0) :
    (1-PowerSeries.X : PowerSeries ℤ)^(n+1) * rowSeries n = numerator cs := by
  apply PowerSeries.ext
  intro i
  rw [numerator, PowerSeries.coeff_mk]
  by_cases hi : i < 2*n-1
  · rw [coeff_difference f _ h]
    exact hc ⟨i,hi⟩
  · rw [(row_recurrence_cutoff n hn).2 i (by omega), List.getElem?_eq_none (by omega)]
    rfl

private def fifth (i : ℕ) : ℤ :=
  if i = 0 then 0 else if i = 1 then 32 else if i = 2 then 216
  else value i [0, 5, 25, 0, 5, 1]

private def sixth (i : ℕ) : ℤ :=
  if i = 0 then 0 else if i = 1 then 64 else if i = 2 then 622 else if i = 3 then 3349
  else value i [98, -61, 25, 55, -5, 6, 1]

theorem a250354 :
    (1-PowerSeries.X : PowerSeries ℤ)^6 * rowSeries 5 =
      numerator [0, 32, 24, 72, -4, 36, -66, 32, -6] := by
  refine verify (n := 5) (f := fifth) (by decide) _ ?_ rfl (by decide +kernel)
  intro i
  obtain ⟨h₁, h₂, _⟩ := initial_rows
  rw [rowSeries, PowerSeries.coeff_mk, fifth]
  split_ifs <;> first | rfl | (subst i; simp [h₁, h₂]) | exact row5 _ (by omega)

theorem a250355 :
    (1-PowerSeries.X : PowerSeries ℤ)^7 * rowSeries 6 =
      numerator [0, 64, 174, 339, 113, 204, 168, -847, 783, -336, 58] := by
  refine verify (n := 6) (f := sixth) (by decide) _ ?_ rfl (by decide +kernel)
  intro i
  obtain ⟨_, _, h₁, h₂, h₃⟩ := initial_rows
  rw [rowSeries, PowerSeries.coeff_mk, sixth]
  split_ifs <;> first | rfl | (subst i; simp [h₁, h₂, h₃]) | exact row6 _ (by omega)

end RowSeries

end ConjectureLab.ShiftedArraysTable

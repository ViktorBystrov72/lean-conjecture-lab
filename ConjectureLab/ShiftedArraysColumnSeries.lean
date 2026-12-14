module

public import ConjectureLab.ShiftedArraysMoments
public import Mathlib.RingTheory.PowerSeries.Trunc

/-! # Column generating functions of A250351

The characteristic denominator Q need not be in lowest terms for the
degree difference. The recurrence extends to an integer sequence starting
with a nonzero term followed by exactly 3(k−1)−1 zeros, then the column
itself. Its generating function gives the top coefficient of QF.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable
open Finset Polynomial Orbit
open scoped Classical

variable {k : ℕ}

/-- The series over all lengths, starting with the empty array. -/
def columnSeries (k : ℕ) : PowerSeries ℤ := PowerSeries.mk fun n => (count n k : ℤ)

/-- The reciprocal characteristic polynomial, written using the forward coefficients. -/
def columnDenominator (k : ℕ) : ℤ[X] :=
  ∑ i ∈ range (3 * 2^(k-2) + 1), C (recurrenceCoeff k i) * X^(3 * 2^(k-2) - i)

namespace ColumnSeries

abbrev d (k : ℕ) := 3 * 2^(k-2)
abbrev gap (k : ℕ) := 3*(k-1)

/-- Coefficients of the reciprocal polynomial, including the zero tail. -/
theorem denominator_coeff (k m : ℕ) :
    (columnDenominator k).coeff m =
      if m ≤ d k then recurrenceCoeff k (d k-m) else 0 := by
  rw [columnDenominator, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split
  · rw [sum_eq_single_of_mem (d k-m) (mem_range.mpr (by unfold d; omega))]
    · simp [d, show 3 * 2^(k-2) - (3 * 2^(k-2)-m) = m by unfold d at *; omega]
    · intro i hi hn
      have := mem_range.mp hi
      split <;> unfold d at * <;> omega
  · refine sum_eq_zero fun i _ => ?_
    split <;> unfold d at * <;> omega

private theorem bound (hk : 2 ≤ k) : gap k ≤ d k := by
  have h := Nat.lt_two_pow_self (n := k-2)
  unfold gap d
  omega

private def shiftedSeries (k : ℕ) : PowerSeries ℤ := PowerSeries.mk (moment k)

private theorem formula (hk : 2 ≤ k) : shiftedSeries k =
    PowerSeries.C (moment k 0) + PowerSeries.X^(gap k) * columnSeries k := by
  apply PowerSeries.ext
  intro n
  rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_X_pow_mul',
    shiftedSeries, PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · rw [ite_eq_left hn, ite_eq_right (show ¬gap k ≤ n by unfold gap; omega), add_zero, hn]
  rw [ite_eq_right hn, zero_add]
  split
  · rw [columnSeries, PowerSeries.coeff_mk, ← moment_count hk]
    congr 1
    unfold gap at *
    omega
  · exact moment_vanish hk (by omega) (by unfold gap at *; omega)

private theorem convolution (hk : 2 ≤ k) (n : ℕ) :
    PowerSeries.coeff (n+d k) ((columnDenominator k : PowerSeries ℤ) * shiftedSeries k) = 0 := by
  rw [columnDenominator, ← coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul, map_sum]
  refine Eq.trans ?_ (moment_recurrence hk n)
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, coe_C, Polynomial.coe_pow, coe_X, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_left (by unfold d; omega), shiftedSeries, PowerSeries.coeff_mk]
  rw [show n+d k - (3 * 2^(k-2)-i) = n+i by unfold d; omega]

private theorem high_terms (hk : 2 ≤ k) {n : ℕ} (hn : d k ≤ n+gap k) :
    PowerSeries.coeff n ((columnDenominator k : PowerSeries ℤ) * columnSeries k) =
      -((columnDenominator k).coeff (n+gap k) * moment k 0) := by
  have e := convolution hk (n+gap k - d k)
  rw [Nat.sub_add_cancel hn, formula hk, mul_add, map_add, PowerSeries.coeff_mul_C,
    coeff_coe, mul_left_comm, PowerSeries.coeff_X_pow_mul] at e
  exact eq_neg_of_add_eq_zero_right e

private theorem last_nonzero (hk : 2 ≤ k) :
    PowerSeries.coeff (d k-gap k) ((columnDenominator k : PowerSeries ℤ) * columnSeries k) ≠ 0 := by
  have h := bound hk
  rw [high_terms hk (by omega), Nat.sub_add_cancel h, denominator_coeff,
    ite_eq_left le_rfl, Nat.sub_self, moment_zero hk]
  have h₀ : recurrenceCoeff k 0 ≠ 0 := (stable_recurrence hk).2.1.ne_zero
  split <;> exact neg_ne_zero.mpr (mul_ne_zero h₀ (pow_ne_zero _ (by decide)))

private theorem tail_zero (hk : 2 ≤ k) {n : ℕ} (hn : d k-gap k < n) :
    PowerSeries.coeff n ((columnDenominator k : PowerSeries ℤ) * columnSeries k) = 0 := by
  rw [high_terms hk (by omega), denominator_coeff, ite_eq_right (by omega), zero_mul, neg_zero]

end ColumnSeries

open ColumnSeries

theorem empty_count (k : ℕ) : count 0 k = 1 := by
  have h (w : Word 0 k) : valid w := fun t => Fin.elim0 t.val.1
  simp [count, Fintype.card_subtype, h, Word]

/-- The denominator is precisely det(I − z M), including the correct
orientation of its coefficients. -/
theorem column_determinant (hk : 2 ≤ k) :
    columnDenominator k = (transfer k).charpolyRev := by
  ext i
  rw [← Matrix.reverse_charpoly, coeff_reverse, Matrix.charpoly_natDegree_eq_dim, state_count,
    denominator_coeff]
  have hd : 2^k = 2^(k-2) + d k := dimension_split hk
  by_cases hi : i ≤ d k
  · rw [ite_eq_left hi, revAt_le (hi.trans (hd.symm ▸ Nat.le_add_left _ _)), recurrenceCoeff,
      hd, Nat.add_sub_assoc hi]
  rw [ite_eq_right hi]
  by_cases he : i ≤ 2^k
  · rw [revAt_le he, low_coeff_zero hk (by omega)]
  · rw [revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt]
    rw [Matrix.charpoly_natDegree_eq_dim, state_count]
    omega

/-- Degree, constant term and leading coefficient of the characteristic denominator. -/
theorem column_denominator (hk : 2 ≤ k) :
    (columnDenominator k).natDegree = 3 * 2^(k-2) ∧
    (columnDenominator k).coeff 0 = 1 ∧ IsUnit (columnDenominator k).leadingCoeff := by
  have h : IsUnit ((columnDenominator k).coeff (d k)) := by
    rw [denominator_coeff, ite_eq_left le_rfl, Nat.sub_self]
    exact (stable_recurrence hk).2.1
  have hd : (columnDenominator k).natDegree = d k := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) (le_natDegree_of_ne_zero h.ne_zero)
    intro m hm
    rw [denominator_coeff, ite_eq_right (by omega)]
  refine ⟨hd, ?_, by rwa [leadingCoeff, hd]⟩
  rw [denominator_coeff, ite_eq_left (Nat.zero_le _), Nat.sub_zero, d, recurrenceCoeff_monic hk]

/-- The exact degree gap for every k ≥ 2. This identity survives cancellation
of any common factor in the numerator and denominator. -/
theorem column_generating_function (hk : 2 ≤ k) :
    ∃ P : ℤ[X], (columnDenominator k : PowerSeries ℤ) * columnSeries k = (P : PowerSeries ℤ) ∧
      P.coeff 0 = 1 ∧ P.natDegree + 3*(k-1) = (columnDenominator k).natDegree ∧
      P.leadingCoeff = -((columnDenominator k).leadingCoeff *
        (if k%2 = 0 then (-1 : ℤ)^(k/2) else (2 : ℤ)^((k-3)/2))) := by
  let f := (columnDenominator k : PowerSeries ℤ) * columnSeries k
  let P := PowerSeries.trunc (d k-gap k+1) f
  have h := bound hk
  have he : f = (P : PowerSeries ℤ) := by
    apply PowerSeries.ext
    intro n
    rw [coeff_coe, PowerSeries.coeff_trunc]
    split
    · rfl
    · exact tail_zero hk (by omega)
  have hd : P.natDegree = d k-gap k := by
    refine le_antisymm (Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt _ _))
      (le_natDegree_of_ne_zero ?_)
    rw [← coeff_coe, ← he]
    exact last_nonzero hk
  have hq : (columnDenominator k).natDegree = d k := (column_denominator hk).1
  refine ⟨P, he, ?_, ?_, ?_⟩
  · rw [← coeff_coe, ← he, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [f, columnSeries, (column_denominator hk).2.1, empty_count]
  · rw [hd, hq]
    exact Nat.sub_add_cancel h
  · rw [leadingCoeff, leadingCoeff, hd, hq, ← coeff_coe, ← he]
    unfold f
    rw [high_terms hk (by omega), Nat.sub_add_cancel h, moment_zero hk]
/-- Even a recurrence valid only from some later length has order at least 3(k−1).
The first nontrivial Hankel minor of the backward extension is triangular. -/
theorem column_order_lower_bound (hk : 2 ≤ k) : OrderAtLeast k (3*(k-1)) := by
  intro x m hx
  let f := fun i => (moment k i : ℚ)
  have hf (n : ℕ) := congrArg (Int.cast (R := ℚ)) (moment_recurrence hk n)
  have h (n : ℕ) (hn : m+gap k ≤ n) : ∑ i, f (n+i.val) * x i = 0 := by
    refine Eq.trans ?_ (hx (n-gap k) (by omega))
    refine sum_congr rfl fun i _ => ?_
    rw [show n+i.val = n-gap k+i.val+3*(k-1) by unfold gap at *; omega]
    simp [f, moment_count hk]
  have he := relation_from_start hk f (fun n => by simpa [f] using hf n) x _ h
  let H : Matrix (Fin (gap k)) (Fin (gap k)) ℚ :=
    Matrix.of fun i j => f (i.rev.val+1+j.val)
  have ht : H.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    change (moment k (i.rev.val+1+j.val) : ℚ) = 0
    rw [Fin.val_rev, moment_vanish hk (by omega) (by unfold gap at *; omega), Int.cast_zero]
  have hd : H.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular ht]
    apply prod_ne_zero_iff.mpr
    intro i _
    have hi := i.isLt
    change f (i.rev.val+1+i.val) ≠ 0
    rw [Fin.val_rev, show gap k - (i.val+1)+1+i.val = 0+3*(k-1) by unfold gap at *; omega]
    unfold f
    rw [moment_count hk, empty_count]
    norm_num
  by_contra hne
  apply hd
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨x, hne, ?_⟩
  funext i
  exact he (i.rev.val+1)

end ConjectureLab.ShiftedArraysTable

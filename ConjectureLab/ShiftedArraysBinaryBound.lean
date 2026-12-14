module

public import ConjectureLab.ShiftedArraysBinaryMoments

/-! # A stronger lower bound for odd widths of A250351

The binary backward moments recur arbitrarily far out in the actual
column. This gives both a triangular minor for the rational lower
bound and the exact degree gap over the field of two elements.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable
open Finset Matrix Polynomial ColumnSeries
open scoped Classical

namespace Binary

variable {k m : ℕ}

private theorem image_ticks {p : A} (hp : image k p) (n : ℕ) : image k (tick^[n] p) := by
  cases n with
  | zero => exact hp
  | succ n => exact ⟨tick^[n] p, by rw [Function.iterate_succ_apply']⟩

private theorem cancel_ticks (hk : 2 ≤ k) {p q : A} (hp : image k p) (hq : image k q)
    {n : ℕ} (he : view k (tick^[n] p) = view k (tick^[n] q)) : view k p = view k q := by
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at he
    exact ih (cancel hk (image_ticks hp _) (image_ticks hq _) he)

/-- On the finite image, a repeated state gives a return to the initial
state. Sampling at multiples of N+1 forces a gap exceeding N. -/
private theorem return_time (hk : 2 ≤ k) {p : A} (hp : image k p) (N : ℕ) :
    ∃ r > N, view k (tick^[r] p) = view k p := by
  let f := fun t : ℕ => view k (tick^[t*(N+1)] p)
  obtain ⟨x, y, hn, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨a, b, hab, h⟩ : ∃ a b, a < b ∧ f b = f a := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨x, y, h, he.symm⟩
    · exact ⟨y, x, h, he⟩
  let r := (b-a)*(N+1)
  have hr : N < r := lt_of_lt_of_le (Nat.lt_succ_self N)
    (Nat.le_mul_of_pos_left (N+1) (by omega))
  have ha : b*(N+1) = a*(N+1)+r := by
    unfold r
    rw [← add_mul, Nat.add_sub_of_le hab.le]
  unfold f at h
  rw [ha, Function.iterate_add_apply] at h
  exact ⟨r, hr, cancel_ticks hk (image_ticks hp _) hp h⟩

abbrev width (m : ℕ) := 2*m+1
abbrev distance (m : ℕ) := 4*(2*m+1)-2

theorem column_tail (hm : 2 ≤ m) (N : ℕ) :
    ∃ a ≥ N, ∀ n, (count (a+n) (width m) : F) = seq m n := by
  obtain ⟨r, hr, he⟩ := return_time (by omega) (v_image (m := m) (by omega) (m+1))
    (N + distance m)
  refine ⟨r-distance m, by omega, fun n => ?_⟩
  rw [width, ← seq_count hm, show r-distance m+n+(4*(2*m+1)-2) = n+r by
    unfold distance at *; omega, seq, seq, Function.iterate_add_apply]
  exact form_congr rfl (ticks_congr (by omega) he n)

/-- A triangular minor with odd determinant, as far along the column
as desired. -/
theorem minor (hm : 2 ≤ m) (N : ℕ) :
    ∃ a ≥ N, let H : Matrix (Fin (distance m)) (Fin (distance m)) ℤ :=
      Matrix.of fun i j => count (a+(i.rev.val+1+j.val)) (width m)
    ((Int.castRingHom F).mapMatrix H).det ≠ 0 := by
  obtain ⟨a, ha, he⟩ := column_tail hm N
  refine ⟨a, ha, ?_⟩
  let H : Matrix (Fin (distance m)) (Fin (distance m)) ℤ :=
    Matrix.of fun i j => count (a+(i.rev.val+1+j.val)) (width m)
  let A := (Int.castRingHom F).mapMatrix H
  have h (i j) : A i j = seq m (i.rev.val+1+j.val) := by simp [A, H, he]
  have ht : A.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    rw [h, Fin.val_rev]
    apply seq_vanish hm (by omega)
    unfold distance at *
    omega
  change A.det ≠ 0
  rw [det_of_isUpperTriangular ht]
  refine prod_ne_zero_iff.mpr fun i _ => ?_
  rw [h, Fin.val_rev, show distance m - (i.val+1)+1+i.val = 0+distance m by omega,
      distance, seq_count hm, empty_count, Nat.cast_one]
  exact one_ne_zero

theorem lower (hm : 2 ≤ m) : OrderAtLeast (width m) (distance m) := by
  intro x N hx
  obtain ⟨a, ha, h⟩ := minor hm N
  let H : Matrix (Fin (distance m)) (Fin (distance m)) ℤ :=
    Matrix.of fun i j => count (a+(i.rev.val+1+j.val)) (width m)
  by_contra hne
  have hs : ((Int.castRingHom ℚ).mapMatrix H).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨x, hne, ?_⟩
    funext i
    simpa [mulVec, dotProduct, H, add_assoc] using hx (a+(i.rev.val+1)) (by omega)
  rw [← RingHom.map_det] at hs
  have hd : H.det = 0 := by simpa using hs
  apply h
  change ((Int.castRingHom F).mapMatrix H).det = 0
  rw [← RingHom.map_det, hd, map_zero]

/-! ## The reduced degree difference modulo two -/

private def extended (m : ℕ) : PowerSeries ℤ :=
  1 + PowerSeries.X ^ distance m * columnSeries (width m)

private theorem extended_coeff (hm : 2 ≤ m) (n : ℕ) :
    (PowerSeries.coeff (R := ℤ) n (extended m) : F) = seq m n := by
  rw [extended, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow_mul']
  by_cases hn : n = 0
  · rw [hn, ite_eq_left rfl, ite_eq_right (by unfold distance; omega),
      add_zero, Int.cast_one, seq_zero hm]
  rw [ite_eq_right hn, zero_add]
  split
  · rw [columnSeries, PowerSeries.coeff_mk, Int.cast_natCast, width, ← seq_count hm]
    congr 1
    unfold distance at *
    omega
  · rw [Int.cast_zero, seq_vanish hm (by omega) (by unfold distance at *; omega)]

private theorem convolution (hm : 2 ≤ m) (n : ℕ) :
    (PowerSeries.coeff (R := ℤ) (n+d (width m))
      ((columnDenominator (width m) : PowerSeries ℤ) * extended m) : F) = 0 := by
  obtain ⟨a, _, ha⟩ := column_tail hm 0
  have he := congrArg (Int.cast (R := F))
    ((stable_recurrence (k := width m) (by unfold width; omega)).2.2 (a+n))
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, add_assoc, ha] at he
  rw [columnDenominator, ← coeToPowerSeries.ringHom_apply, map_sum,
    Finset.sum_mul, map_sum, Int.cast_sum]
  refine Eq.trans ?_ he
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, coe_C, Polynomial.coe_pow, coe_X,
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_left (by unfold d; omega), Int.cast_mul, extended_coeff hm]
  rw [show n+d (width m) - (3 * 2^(width m-2)-i) = n+i by unfold d; omega]

private theorem leading (hm : 2 ≤ m) :
    ((columnDenominator (width m)).coeff (d (width m)) : F) ≠ 0 := by
  rw [denominator_coeff, ite_eq_left le_rfl, Nat.sub_self]
  rcases recurrenceCoeff_unit (k := width m) (by unfold width; omega) with h | h <;> simp [h]

private theorem high (hm : 2 ≤ m) {n : ℕ} (hn : d (width m) ≤ n) :
    ((columnDenominator (width m)).coeff n : F) +
      (if distance m ≤ n then
        (PowerSeries.coeff (R := ℤ) (n-distance m)
          ((columnDenominator (width m) : PowerSeries ℤ) * columnSeries (width m)) : F)
      else 0) = 0 := by
  have e := convolution hm (n-d (width m))
  rw [Nat.sub_add_cancel hn, extended, mul_add, mul_one, map_add, coeff_coe,
      mul_left_comm, PowerSeries.coeff_X_pow_mul', Int.cast_add, apply_ite (Int.cast (R := F)),
      Int.cast_zero] at e
  exact e

theorem gap_exact (hm : 2 ≤ m) {P : ℤ[X]}
    (hP : (columnDenominator (width m) : PowerSeries ℤ) * columnSeries (width m) =
      (P : PowerSeries ℤ)) :
    (P.map (Int.castRingHom F)).natDegree + distance m =
      ((columnDenominator (width m)).map (Int.castRingHom F)).natDegree := by
  have hk : 2 ≤ width m := by unfold width; omega
  have hu := (column_denominator hk).2.2.map (Int.castRingHom F)
  have hd := high hm (n := d (width m)) le_rfl
  rw [hP, coeff_coe] at hd
  have he := leading hm
  split at hd
  next hn =>
    have h₁ : (P.map (Int.castRingHom F)).natDegree = d (width m)-distance m := by
      apply le_antisymm
      · apply natDegree_le_iff_coeff_eq_zero.mpr
        intro n h
        have hh := high hm (n := n+distance m) (by omega)
        rw [hP, coeff_coe, denominator_coeff, ite_eq_right (by omega), Int.cast_zero,
          zero_add, ite_eq_left (by omega), Nat.add_sub_cancel] at hh
        rw [coeff_map]
        exact hh
      · apply le_natDegree_of_ne_zero
        rw [coeff_map]
        intro hz
        exact he (by change (P.coeff _ : F) = 0 at hz; rwa [hz, add_zero] at hd)
    rw [h₁, Nat.sub_add_cancel hn, natDegree_map_of_leadingCoeff_ne_zero _ hu.ne_zero,
      (column_denominator hk).1]
  next => exact (he (by rwa [add_zero] at hd)).elim

end Binary

variable {k : ℕ}

/-- The improved lower bound applies even to recurrences on a tail. -/
theorem odd_column_lower_bound (hk : 5 ≤ k) (ho : k%2 = 1) :
    OrderAtLeast k (4*k-2) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 2*m+1 := ⟨k/2, by omega⟩
  exact Binary.lower (by omega)

/-- For odd widths at least five, reducing the determinant fraction
modulo two increases the degree difference to exactly 4k−2. -/
theorem odd_binary_gap (hk : 5 ≤ k) (ho : k%2 = 1) {P : ℤ[X]}
    (hP : (columnDenominator k : PowerSeries ℤ) * columnSeries k = (P : PowerSeries ℤ)) :
    (P.map (Int.castRingHom (ZMod 2))).natDegree + (4*k-2) =
      ((columnDenominator k).map (Int.castRingHom (ZMod 2))).natDegree := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 2*m+1 := ⟨k/2, by omega⟩
  exact Binary.gap_exact (m := m) (by omega) hP

end ConjectureLab.ShiftedArraysTable

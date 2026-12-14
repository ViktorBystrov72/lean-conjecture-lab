module

public import ConjectureLab.ShiftedArraysColumnSeries
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.Polynomial.FieldDivision

/-! # Cancellation and the least column order of A250351

Order is measured over the rationals and relations may start on a tail.
A polynomial times the series is a polynomial precisely when the reversed
coefficient list gives such a relation.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable
open Finset Polynomial

namespace Cancellation

variable {k d : ℕ}

private def series (k : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => (count n k : ℚ)

private def polynomial (x : Fin d → ℚ) : ℚ[X] :=
  ∑ i, C (x i) * X^i.rev.val

private theorem coeff (x : Fin d → ℚ) (i : Fin d) :
    (polynomial x).coeff i.rev.val = x i := by
  rw [polynomial, finsetSum_coeff, sum_eq_single i]
  · simp
  · intro j hj hn
    rw [coeff_C_mul_X_pow, ite_eq_right]
    exact fun he => hn (Fin.rev_injective (Fin.ext he.symm))
  · simp

private theorem short (hd : 0 < d) (x : Fin d → ℚ) :
    (polynomial x).natDegree < d := by
  apply Nat.lt_of_le_of_lt _ (show d-1 < d by omega)
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
  rw [natDegree_C, natDegree_X_pow, Fin.val_rev]
  omega

private theorem expand {Q : ℚ[X]} (hQ : Q.natDegree < d) :
    polynomial (fun i : Fin d => Q.coeff i.rev.val) = Q := by
  conv_rhs => rw [Q.as_sum_range_C_mul_X_pow' hQ, ← Fin.sum_univ_eq_sum_range]
  exact Equiv.sum_comp Fin.revPerm (fun i : Fin d => C (Q.coeff i.val) * X^i.val)

private theorem convolution (k : ℕ) (hd : 0 < d) (x : Fin d → ℚ) (n : ℕ) :
    PowerSeries.coeff (n+(d-1)) ((polynomial x : PowerSeries ℚ) * series k) =
      ∑ i, (count (n+i.val) k : ℚ) * x i := by
  rw [polynomial, ← coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, coe_C, Polynomial.coe_pow,
    coe_X, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_left (by rw [Fin.val_rev]; omega), series, PowerSeries.coeff_mk,
    Fin.val_rev, show n+(d-1)-(d-(i.val+1)) = n+i.val by omega, mul_comm]

private theorem no_shorter (hd : 0 < d) : OrderAtLeast k d ↔
    ∀ Q P : ℚ[X], (Q : PowerSeries ℚ) * series k = (P : PowerSeries ℚ) →
      Q.natDegree < d → Q = 0 := by
  constructor
  · intro h Q P he hQ
    let x := fun i : Fin d => Q.coeff i.rev.val
    have hx : polynomial x = Q := expand hQ
    have hz : x = 0 := by
      apply h x (P.natDegree+1)
      intro n hn
      rw [← convolution k hd, hx, he, coeff_coe, coeff_eq_zero_of_natDegree_lt (by omega)]
    rw [← hx, hz]
    simp [polynomial]
  · intro h x m hx
    let S := (polynomial x : PowerSeries ℚ) * series k
    have he : S = (PowerSeries.trunc (m+d) S : PowerSeries ℚ) := by
      apply PowerSeries.ext
      intro n
      rw [coeff_coe, PowerSeries.coeff_trunc]
      split
      · rfl
      · obtain ⟨i,rfl⟩ : ∃ i, n = i+(d-1) := ⟨n-(d-1), by omega⟩
        exact (convolution k hd x i).trans (hx i (by omega))
    have hz := h (polynomial x) _ he (short hd x)
    funext i
    rw [← coeff x i, hz, coeff_zero, Pi.zero_apply]

private theorem reduced_order {Q P : ℚ[X]} (hq : Q ≠ 0) (hc : IsCoprime P Q)
    (he : (Q : PowerSeries ℚ) * series k = (P : PowerSeries ℚ)) :
    OrderAtLeast k d ↔ d ≤ Q.natDegree := by
  by_cases hd : d = 0
  · subst d
    exact iff_of_true (fun x _ _ => funext fun i => Fin.elim0 i) (Nat.zero_le _)
  rw [no_shorter (by omega)]
  constructor
  · intro h
    by_contra! hn
    exact hq (h Q P he hn)
  · intro h W R hw hW
    have hb : W*P = Q*R := by
      apply coe_injective ℚ
      rw [Polynomial.coe_mul, Polynomial.coe_mul, ← he, ← hw, mul_left_comm]
    have ht := hc.symm.dvd_of_dvd_mul_right (show Q ∣ W*P from ⟨R, hb⟩)
    by_contra hn
    exact hW.not_ge (h.trans (natDegree_le_of_dvd ht hn))

private theorem criterion {Q P : ℚ[X]} (hd : 0 < d) (hdq : Q.natDegree = d)
    (he : (Q : PowerSeries ℚ) * series k = (P : PowerSeries ℚ)) :
    OrderAtLeast k d ↔ IsCoprime P Q := by
  constructor
  · intro h
    rw [no_shorter hd] at h
    apply IsRelPrime.isCoprime
    rintro a ⟨p, rfl⟩ ⟨q, rfl⟩
    have hn : a*q ≠ 0 := by intro hz; rw [hz, natDegree_zero] at hdq; omega
    obtain ⟨ha,hq⟩ := mul_ne_zero_iff.mp hn
    have ha' : (a : PowerSeries ℚ) ≠ 0 := fun hz =>
      ha (coe_injective ℚ (hz.trans coe_zero.symm))
    rw [Polynomial.coe_mul, Polynomial.coe_mul, mul_assoc] at he
    have hs := mul_left_cancel₀ ha' he
    rw [natDegree_mul ha hq] at hdq
    have hh : ¬ q.natDegree < d := fun hq' => hq (h q p hs hq')
    rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree ha, show a.natDegree = 0 by omega]
    rfl
  · intro hc
    have hq : Q ≠ 0 := by intro hz; rw [hz, natDegree_zero] at hdq; omega
    exact (reduced_order hq hc he).mpr hdq.ge

private theorem rationalize (k : ℕ) {Q P : ℤ[X]}
    (he : (Q : PowerSeries ℤ) * columnSeries k = (P : PowerSeries ℤ)) :
    (Q.map (Int.castRingHom ℚ) : PowerSeries ℚ) * series k =
      (P.map (Int.castRingHom ℚ) : PowerSeries ℚ) := by
  let f := Int.castRingHom ℚ
  have hp (p : ℤ[X]) : PowerSeries.map f (p : PowerSeries ℤ) =
      (p.map f : PowerSeries ℚ) := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_map, coeff_coe, coeff_coe, coeff_map]
  have h : PowerSeries.map f (columnSeries k) = series k := by
    apply PowerSeries.ext
    intro n
    simp [PowerSeries.coeff_map, series, f, columnSeries]
  have hr := congrArg (PowerSeries.map f) he
  rw [map_mul, hp, hp, h] at hr
  exact hr

private theorem after_cancellation {Q P : ℚ[X]} (hq : Q ≠ 0)
    (he : (Q : PowerSeries ℚ) * series k = (P : PowerSeries ℚ)) :
    OrderAtLeast k d ↔ d ≤ Q.natDegree - (gcd P Q).natDegree := by
  let G := gcd P Q
  obtain ⟨p, hp⟩ : G ∣ P := gcd_dvd_left P Q
  obtain ⟨q, hq'⟩ : G ∣ Q := gcd_dvd_right P Q
  have hn : G*q ≠ 0 := hq' ▸ hq
  obtain ⟨hG, hq₀⟩ := mul_ne_zero_iff.mp hn
  have hc : IsCoprime p q := by
    apply IsRelPrime.isCoprime
    intro t ht ht'
    apply isUnit_of_dvd_one
    rw [← mul_dvd_mul_iff_left hG, mul_one]
    exact dvd_gcd (hp.symm ▸ (mul_dvd_mul_left G ht)) (hq'.symm ▸ (mul_dvd_mul_left G ht'))
  have hG' : (G : PowerSeries ℚ) ≠ 0 :=
    fun hz => hG (coe_injective ℚ (hz.trans coe_zero.symm))
  rw [hp, hq', Polynomial.coe_mul, Polynomial.coe_mul, mul_assoc] at he
  change OrderAtLeast k d ↔ d ≤ Q.natDegree - G.natDegree
  rw [reduced_order hq₀ hc (mul_left_cancel₀ hG' he), hq', natDegree_mul hG hq₀,
    Nat.add_sub_cancel_left]

end Cancellation

/-- The determinant recurrence is minimal on every tail precisely when
the determinant representation is reduced over the rationals. -/
theorem order_iff_coprime {k : ℕ} (hk : 2 ≤ k) {P : ℤ[X]}
    (hP : (columnDenominator k : PowerSeries ℤ) * columnSeries k = (P : PowerSeries ℤ)) :
    OrderAtLeast k (3 * 2^(k-2)) ↔
      IsCoprime (P.map (Int.castRingHom ℚ)) ((columnDenominator k).map (Int.castRingHom ℚ)) := by
  apply Cancellation.criterion (by positivity) _ (Cancellation.rationalize k hP)
  rw [natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ) from
    Int.cast_injective), (column_denominator hk).1]

/-- Exact order formula, including the possibility of cancellation. -/
theorem column_order_formula {k : ℕ} (hk : 2 ≤ k) {P : ℤ[X]}
    (hP : (columnDenominator k : PowerSeries ℤ) * columnSeries k = (P : PowerSeries ℤ))
    (r : ℕ) :
    OrderAtLeast k r ↔ r ≤ 3 * 2^(k-2) -
      (gcd (P.map (Int.castRingHom ℚ)) ((columnDenominator k).map (Int.castRingHom ℚ))).natDegree := by
  have hd : ((columnDenominator k).map (Int.castRingHom ℚ)).natDegree = 3 * 2^(k-2) := by
    rw [natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℚ) from
      Int.cast_injective), (column_denominator hk).1]
  have hq : (columnDenominator k).map (Int.castRingHom ℚ) ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hd
    exact (show 0 < 3 * 2^(k-2) by positivity).ne hd
  rw [Cancellation.after_cancellation hq (Cancellation.rationalize k hP), hd]

/-- Certify a rational generating function using just the first d+r
coefficients. This works also when the proposed order r is smaller
than the stable rank and the vector recurrence fails. -/
theorem column_fraction_of_prefix {k : ℕ} (hk : 2 ≤ k) {P Q : ℤ[X]}
    (h : P.natDegree < Q.natDegree)
    (hc : ∀ i < 3 * 2^(k-2) + Q.natDegree,
      PowerSeries.coeff i ((Q : PowerSeries ℤ) * columnSeries k) = P.coeff i) :
    (Q : PowerSeries ℤ) * columnSeries k = (P : PowerSeries ℤ) := by
  obtain ⟨A, ha, _, hd, _⟩ := column_generating_function hk
  let B := columnDenominator k
  have hb : B.natDegree = 3 * 2^(k-2) := (column_denominator hk).1
  have ha' : A.natDegree < 3 * 2^(k-2) := by
    rw [show columnDenominator k = B from rfl, hb] at hd
    omega
  let T := (Q : PowerSeries ℤ) * columnSeries k - P
  have ht : ((A*Q - B*P : ℤ[X]) : PowerSeries ℤ) = B*T := by
    unfold T
    rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul, ← ha, mul_sub,
      mul_assoc, mul_comm (columnSeries k)]
  have deg : (A*Q - B*P).natDegree < 3 * 2^(k-2) + Q.natDegree := by
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt natDegree_mul_le (by omega)
    · exact lt_of_le_of_lt natDegree_mul_le (by omega)
  have hz : (B : PowerSeries ℤ)*T = 0 := by
    apply PowerSeries.ext
    intro n
    rw [map_zero]
    by_cases hn : n < 3 * 2^(k-2) + Q.natDegree
    · rw [PowerSeries.coeff_mul]
      refine sum_eq_zero fun i hi => ?_
      have e := mem_antidiagonal.mp hi
      unfold T
      rw [map_sub, coeff_coe P, hc _ (by omega), sub_self, mul_zero]
    · rw [← ht, coeff_coe, coeff_eq_zero_of_natDegree_lt (by omega)]
  have hn : (B : PowerSeries ℤ) ≠ 0 := by
    intro he
    have hx := congrArg (PowerSeries.coeff 0) he
    rw [map_zero, coeff_coe] at hx
    exact (one_ne_zero : (1 : ℤ) ≠ 0) ((column_denominator hk).2.1.symm.trans hx)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)

end ConjectureLab.ShiftedArraysTable

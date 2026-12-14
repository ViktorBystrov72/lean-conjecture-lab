module

public import ConjectureLab.ShiftedArraysHankel
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-! # A smaller Hankel test for the columns of A250351

Shift the column back by ℓ−1 places, where ℓ = 3(k−1). Those entries are
zero. Multiplying the resulting Hankel matrix on the left and right by
triangular matrices from the reciprocal series splits off a unimodular
block of size ℓ. The complementary block uses counts only up to 2d−ℓ−1.
All operations work over the integers and preserve rank over every field.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable
open Finset Matrix Orbit ColumnSeries
open scoped Classical

namespace Reciprocal

variable {k : ℕ}

/-- Coefficients of the inverse of the generating function, with the empty array. -/
def coeff (k i : ℕ) : ℤ :=
  PowerSeries.coeff i ((columnSeries k).invOfUnit 1)

@[simp] theorem coeff_zero (k : ℕ) : coeff k 0 = 1 := by
  rw [coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit]
  simp

private def shifted (k s : ℕ) : Matrix (Fin (d k)) (Fin (d k)) ℤ :=
  Matrix.of fun i j => moment k (s + i.val + j.val)

private def replaceFirst (k : ℕ) : Matrix (Fin (d k)) (Fin (d k)) ℤ :=
  Matrix.of fun i j => if i.val = 0 then -recurrenceCoeff k j.val else if i = j then 1 else 0

private def companion (k : ℕ) : Matrix (Fin (d k)) (Fin (d k)) ℤ :=
  (replaceFirst k).submatrix (finRotate (d k)) (Equiv.refl _)

private theorem companion_det (hk : 2 ≤ k) :
    (companion k).det = (-1)^d k * (columnDenominator k).leadingCoeff := by
  have h : (replaceFirst k).IsUpperTriangular := by
    intro i j h
    have hij : j.val < i.val := h
    rw [replaceFirst, of_apply, ite_eq_right (show i.val ≠ 0 by omega),
      ite_eq_right (show i ≠ j by omega)]
  have hu : (replaceFirst k).det = -recurrenceCoeff k 0 := by
    rw [Matrix.det_of_isUpperTriangular h]
    let z : Fin (d k) := ⟨0, by unfold d; positivity⟩
    rw [prod_eq_single_of_mem z (mem_univ z)]
    · rw [replaceFirst, of_apply, show z.val = 0 from rfl, ite_eq_left rfl]
    · intro i _ hi
      rw [replaceFirst, of_apply, ite_eq_right (show i.val ≠ 0 from fun e => hi (Fin.ext e)),
        ite_eq_left rfl]
  have hd : 1 ≤ d k := by unfold d; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have he : (columnDenominator k).leadingCoeff = recurrenceCoeff k 0 := by
    rw [Polynomial.leadingCoeff, (column_denominator hk).1, denominator_coeff, ite_eq_left le_rfl,
      Nat.sub_self]
  change ((replaceFirst k).submatrix (finRotate (d k)) id).det = _
  rw [det_permute, sign_finRotate, hu, he]
  have hp : (-1 : ℤ)^d k = (-1)^(d k-1) * -1 := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  rw [hp]
  simp

private theorem companion_unit (hk : 2 ≤ k) : IsUnit (companion k).det := by
  rw [companion_det hk]
  exact (isUnit_one.neg.pow _).mul (column_denominator hk).2.2

private theorem rotate {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val + 1 = n then 0 else i.val + 1 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [coe_finRotate]
    simp [Fin.ext_iff]

private def rows (k : ℕ) (f : ℕ → Fin (d k) → ℤ) (s : ℕ) :
    Matrix (Fin (d k)) (Fin (d k)) ℤ := Matrix.of fun i j => f (s+i.val) j

private theorem shift (hk : 2 ≤ k) (f : ℕ → Fin (d k) → ℤ)
    (hf : ∀ s j, ∑ a ∈ range (d k+1), recurrenceCoeff k a * f (s+a) j = 0) (s : ℕ) :
    companion k * rows k f s = rows k f (s+1) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [companion, submatrix_apply, replaceFirst, rows, of_apply, Equiv.refl_apply]
  by_cases hi : i.val + 1 = d k
  · have hz : (finRotate (d k) i).val = 0 := by rw [rotate, ite_eq_left hi]
    simp only [hz, ite_true, neg_mul, sum_neg_distrib]
    have h := hf s j
    rw [sum_range_succ, show recurrenceCoeff k (d k) = 1 from recurrenceCoeff_monic hk,
      one_mul] at h
    rw [← Fin.sum_univ_eq_sum_range] at h
    rw [show s + 1 + i.val = s + d k by omega]
    exact neg_eq_of_add_eq_zero_right h
  · have hz : (finRotate (d k) i).val = i.val+1 := by rw [rotate, ite_eq_right hi]
    simp only [ite_eq_right (show (finRotate (d k) i).val ≠ 0 by omega),
      ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    rw [hz, show s+(i.val+1) = s+1+i.val by omega]

private theorem advance (hk : 2 ≤ k) (f : ℕ → Fin (d k) → ℤ)
    (hf : ∀ s j, ∑ a ∈ range (d k+1), recurrenceCoeff k a * f (s+a) j = 0) (s r : ℕ) :
    companion k ^ r * rows k f s = rows k f (s+r) := by
  induction r with
  | zero => rw [pow_zero, Matrix.one_mul, Nat.add_zero]
  | succ r ih => rw [pow_succ', Matrix.mul_assoc, ih, shift hk f hf, Nat.add_assoc]

private theorem to_hankel (hk : 2 ≤ k) :
    companion k ^ (gap k - 1) * shifted k 1 = hankel k := by
  let f := fun i (j : Fin (d k)) => moment k (i+j.val)
  have hf (s : ℕ) (j : Fin (d k)) :
      ∑ a ∈ range (d k+1), recurrenceCoeff k a * f (s+a) j = 0 := by
    simpa only [f, add_right_comm s j.val, d] using moment_recurrence hk (s+j.val)
  change _ * rows k f 1 = _
  rw [advance hk f hf]
  ext i j
  simp only [rows, of_apply, f, hankel, ← moment_count hk]
  congr 1
  unfold gap
  omega

private theorem vector_recurrence (hk : 2 ≤ k) (s : ℕ) (t : State k) :
    ∑ i ∈ range (d k+1), recurrenceCoeff k i * (transfer k ^ (s+i)) (start k) t = 0 := by
  obtain ⟨q, hq⟩ := start_preimage hk
  have he := congrArg (fun A => q ᵥ* A) (stable_matrix hk (r := k/2+s) (by omega))
  rw [vecMul_sum, vecMul_zero] at he
  refine Eq.trans ?_ (congrFun he t)
  rw [Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [show i+(k/2+s) = k/2+(s+i) by omega, pow_add _ (k/2), vecMul_smul, ← vecMul_vecMul, ← hq]
  simp

/-- The fixed monomial minor of Appendix D can start at any shift,
including zero. It needs no search for a suitable set of coordinates. -/
theorem fixed_square (n s : ℕ) :
    |(hankel (n+2)).det| = (Hankel.fixedOrbit n s).det ^ 2 := by
  have hk : 2 ≤ n+2 := by omega
  have h (r : ℕ) : (Hankel.fixedOrbit n r).det ^ 2 = (Hankel.fixedOrbit n 0).det ^ 2 := by
    let f := fun i (j : Fin (d (n+2))) =>
      (transfer (n+2) ^ i) (start (n+2)) (dual _ (Hankel.coordinates n j).val)
    have e : companion (n+2) ^ r * Hankel.fixedOrbit n 0 = Hankel.fixedOrbit n r := by
      change _ * rows (n+2) f 0 = rows (n+2) f r
      simpa only [Nat.zero_add] using advance hk f (fun m _ => vector_recurrence hk m _) 0 r
    rw [← e, det_mul, mul_pow]
    have hu : IsUnit (companion (n+2) ^ r).det := by
      rw [det_pow]
      exact (companion_unit hk).pow _
    rcases Int.isUnit_iff.mp hu with h | h <;> simp [h]
  rw [Hankel.shifted_square, h (n+2), h s]

/- Multiplying by the reciprocal series in each of the two indices.
The boundary of the intermediate matrix is a single 1 at ℓ−1. -/

private theorem shifted_coeff (hk : 2 ≤ k) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ (gap k-1) * columnSeries k) =
      moment k (n+1) := by
  rw [PowerSeries.coeff_X_pow_mul']
  split
  · rw [columnSeries, PowerSeries.coeff_mk, ← moment_count hk]
    congr 1
    unfold gap at *
    omega
  · exact (moment_vanish hk (by omega) (by unfold gap at *; omega)).symm

private theorem convolution (hk : 2 ≤ k) (n : ℕ) :
    ∑ a ∈ range (n+1), moment k (a+1) * coeff k (n-a) =
      if n+1 = gap k then 1 else 0 := by
  have h : PowerSeries.constantCoeff (columnSeries k) = ↑(1 : ℤˣ) := by
    simp [columnSeries, empty_count]
  have e := congrArg (fun f => PowerSeries.coeff n (PowerSeries.X ^ (gap k-1) * f))
    (PowerSeries.mul_invOfUnit (columnSeries k) 1 h)
  simp only [← mul_assoc, mul_one, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, shifted_coeff hk, PowerSeries.coeff_X_pow] at e
  unfold coeff
  convert e using 1
  split_ifs <;> first | rfl | unfold gap at *; omega

private def row (k i j : ℕ) :=
  ∑ a ∈ range (i+1), coeff k (i-a) * moment k (a+j+1)

private def entry (k i j : ℕ) :=
  ∑ b ∈ range (j+1), row k i b * coeff k (j-b)

private theorem first (hk : 2 ≤ k) (n : ℕ) :
    entry k 0 n = if n+1 = gap k then 1 else 0 := by
  simpa [entry, row] using convolution hk n

private theorem move (k i j : ℕ) :
    row k (i+1) j = row k i (j+1) + coeff k (i+1) * moment k (j+1) := by
  rw [row, sum_range_succ', row]
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, zero_add, add_right_comm _ 1 j, add_assoc]

private theorem diagonal (hk : 2 ≤ k) (i j : ℕ) :
    entry k (i+1) j + (if i+1 = gap k then 1 else 0) * coeff k (j+1) =
      entry k i (j+1) + coeff k (i+1) * (if j+1 = gap k then 1 else 0) := by
  have h : row k i 0 = if i+1 = gap k then 1 else 0 := by
    simpa only [row, Nat.add_zero, mul_comm] using convolution hk i
  rw [entry, entry, sum_range_succ' (n := j+1)]
  simp only [move, add_mul, sum_add_distrib, Nat.succ_sub_succ_eq_sub,
    Nat.sub_zero, h, mul_assoc, ← mul_sum, convolution hk]
  ring

private def result (k i j : ℕ) : ℤ :=
  if i < gap k ∧ j < gap k then
    if gap k ≤ i+j+1 then coeff k (i+j+1-gap k) else 0
  else if gap k ≤ i ∧ gap k ≤ j then -coeff k (i+j+1-gap k) else 0

private theorem evaluate (hk : 2 ≤ k) (i j : ℕ) : entry k i j = result k i j := by
  induction i generalizing j with
  | zero =>
    rw [first hk, result]
    have hg : 0 < gap k := by unfold gap; omega
    by_cases h : j+1 = gap k
    · simp [h, show j < gap k by omega, hg]
    · split_ifs <;> first | rfl | omega
  | succ i ih =>
    apply add_right_cancel (b := (if i+1 = gap k then (1 : ℤ) else 0) * coeff k (j+1))
    rw [diagonal hk, ih]
    unfold result
    rw [show i+1+j+1 = i+(j+1)+1 by omega]
    by_cases hi : i+1 = gap k
    · rw [show i+(j+1)+1-gap k = j+1 by omega]
      by_cases hj : j+1 = gap k
      · rw [show i+1 = j+1 by omega]
        split_ifs <;> omega
      · split_ifs <;> omega
    · by_cases hj : j+1 = gap k
      · rw [show i+(j+1)+1-gap k = i+1 by omega]
        split_ifs <;> omega
      · split_ifs <;> omega

private def lower (k : ℕ) : Matrix (Fin (d k)) (Fin (d k)) ℤ :=
  Matrix.of fun i j => if j.val ≤ i.val then coeff k (i.val-j.val) else 0

private theorem lower_det (k : ℕ) : (lower k).det = 1 := by
  have h : (lower k).IsLowerTriangular := by
    intro i j h
    have hij : i.val < j.val := h
    rw [lower, of_apply, ite_eq_right (by omega)]
  rw [det_of_isLowerTriangular _ h]
  simp [lower]

private theorem evaluate_sum (k : ℕ) (i : Fin (d k)) (f : ℕ → ℤ) :
    ∑ a, lower k i a * f a.val = ∑ a ∈ range (i.val+1), coeff k (i.val-a) * f a := by
  simp only [lower, of_apply, ite_mul, zero_mul]
  rw [Fin.sum_univ_eq_sum_range (fun a => if a ≤ i.val then coeff k (i.val-a) * f a else 0)]
  rw [← sum_subset (range_mono (show i.val+1 ≤ d k from i.isLt)) (fun j _ hj => ?_)]
  · exact sum_congr rfl fun a ha =>
      ite_eq_left (show a ≤ i.val from Nat.le_of_lt_succ (mem_range.mp ha))
  · rw [ite_eq_right (by rw [mem_range] at hj; omega)]

private theorem entries (hk : 2 ≤ k) (i j : Fin (d k)) :
    (lower k * shifted k 1 * (lower k)ᵀ) i j = result k i.val j.val := by
  have h (b : Fin (d k)) : (lower k * shifted k 1) i b = row k i.val b.val := by
    rw [Matrix.mul_apply]
    simp only [shifted, of_apply, show ∀ a : ℕ, 1+a+b.val = a+b.val+1 from fun _ => by omega]
    exact evaluate_sum k i (fun a => moment k (a+b.val+1))
  rw [Matrix.mul_apply, ← evaluate hk]
  simp only [h, transpose_apply, entry, mul_comm (row k i.val _)]
  exact evaluate_sum k j (row k i.val)

private def head (k : ℕ) : Matrix (Fin (gap k)) (Fin (gap k)) ℤ :=
  Matrix.of fun i j => if gap k ≤ i.val+j.val+1 then coeff k (i.val+j.val+1-gap k) else 0

private theorem anti_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hz : ∀ i j : Fin n, i.val+j.val+1 < n → A i j = 0)
    (ho : ∀ i j : Fin n, i.val+j.val+1 = n → A i j = 1) : A.det = (-1)^(n/2) := by
  induction n with
  | zero => rw [det_isEmpty]; rfl
  | succ n ih =>
    rw [det_succ_row_zero, sum_eq_single_of_mem (Fin.last n) (mem_univ _)]
    · rw [Fin.val_last, ho _ _ (by simp), mul_one, Fin.succAbove_last,
        ih (A.submatrix Fin.succ Fin.castSucc) (fun i j hij => hz i.succ j.castSucc (by simp; omega))
          (fun i j hij => ho i.succ j.castSucc (by simp; omega))]
      rw [← pow_add]
      have he : n + n/2 = 2*(n/2)+(n+1)/2 := by omega
      rw [he, pow_add, pow_mul]
      norm_num
    · intro j _ hj
      have : j.val ≠ n := fun e => hj (Fin.ext e)
      rw [hz _ _ (by simp; omega), mul_zero, zero_mul]

private theorem head_sign (k : ℕ) : (head k).det = (-1)^(gap k/2) := by
  apply anti_det
  · intro i j hij
    rw [head, of_apply, ite_eq_right (by omega)]
  · intro i j hij
    rw [head, of_apply, hij, ite_eq_left le_rfl, Nat.sub_self, coeff_zero]

private theorem head_det (k : ℕ) : |(head k).det| = 1 := by
  rw [head_sign]
  simp

/-- Size of the residual test. It is zero at widths two and three. -/
abbrev size (k : ℕ) := d k - gap k

/-- The smaller Hankel matrix uses the coefficients of −1/F after degree ℓ. -/
def tail (k : ℕ) : Matrix (Fin (size k)) (Fin (size k)) ℤ :=
  Matrix.of fun i j => -coeff k (gap k+1+i.val+j.val)

private theorem sizes (hk : 2 ≤ k) : gap k + size k = d k := by
  have := Nat.lt_two_pow_self (n := k-2)
  unfold size gap d
  omega

/-- The first 3(k−1) vectors, with rows indexed by the number of steps. -/
def orbitPrefix (k : ℕ) : Matrix (Fin (gap k)) (State k) ℤ :=
  Matrix.of fun i => (transfer k ^ i.val) (start k)

/-- The prefix has an integral right inverse. Its rows therefore span a
direct summand, with no loss of independence in positive characteristic. -/
theorem prefix_splits (hk : 2 ≤ k) :
    ∃ R : Matrix (State k) (Fin (gap k)) ℤ, orbitPrefix k * R = 1 := by
  have hd : gap k ≤ d k := by have := sizes hk; omega
  let inc := Fin.castLE hd
  let T := companion k ^ (gap k-1)
  have hu : IsUnit T.det := by
    unfold T
    rw [det_pow]
    exact (companion_unit hk).pow _
  let B := T⁻¹ * (Hankel.Krylov k * Hankel.form k)
  have he : B * (Hankel.Krylov k)ᵀ = shifted k 1 := by
    unfold B
    rw [Matrix.mul_assoc, ← Hankel.gram, ← to_hankel hk]
    exact Matrix.nonsing_inv_mul_cancel_left _ _ hu
  let R := B.submatrix inc id * (orbitPrefix k)ᵀ
  have hR : R = (shifted k 1).submatrix inc inc := by
    rw [← he, Matrix.submatrix_mul _ _ inc id inc Function.bijective_id]
    rfl
  have hU : IsUnit R.det := by
    rw [hR]
    let A := ((shifted k 1).submatrix inc inc).submatrix (Equiv.refl _) Fin.revPerm
    have h (i j : Fin (gap k)) : A i j = moment k (1+i.val+(gap k-(j.val+1))) := by
      change moment k (1+i.val+j.rev.val) = _
      rw [Fin.val_rev]
    have ht : A.IsLowerTriangular := by
      intro i j hij
      have : i.val < j.val := hij
      rw [h]
      exact moment_vanish hk (by omega) (by change _ < gap k; omega)
    rw [Int.isUnit_iff_abs_eq, ← abs_det_submatrix_equiv_equiv (Equiv.refl _) Fin.revPerm]
    have hi (i : Fin (gap k)) : A i i = 1 := by
      rw [h, show 1+i.val+(gap k-(i.val+1)) = 0+gap k by omega,
        gap, moment_count hk, empty_count, Int.ofNat_one]
    change |A.det| = _
    rw [det_of_isLowerTriangular _ ht]
    simp [hi]
  refine ⟨(B.submatrix inc id)ᵀ * Rᵀ⁻¹, ?_⟩
  rw [← Matrix.mul_assoc]
  have ht : orbitPrefix k * (B.submatrix inc id)ᵀ = Rᵀ := by
    rw [show R = B.submatrix inc id * (orbitPrefix k)ᵀ from rfl, transpose_mul, transpose_transpose]
  rw [ht, Matrix.mul_nonsing_inv _ (by rwa [det_transpose])]

private def splitIndex (hk : 2 ≤ k) : Fin (gap k) ⊕ Fin (size k) ≃ Fin (d k) :=
  finSumFinEquiv.trans (finCongr (sizes hk))

private theorem split_matrix (hk : 2 ≤ k) :
    (lower k * shifted k 1 * (lower k)ᵀ).submatrix (splitIndex hk) (splitIndex hk) =
      Matrix.fromBlocks (head k) 0 0 (tail k) := by
  ext (i | i) (j | j) <;>
    simp only [submatrix_apply, entries hk, splitIndex, Equiv.trans_apply,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
      Fin.val_castAdd, Fin.val_natAdd, result, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, head, tail, of_apply]
  · rw [ite_eq_left (And.intro i.isLt j.isLt)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    congr 2
    omega

/-- Retain the sign of each of the two unimodular changes. -/
theorem signed_det (hk : 2 ≤ k) : (hankel k).det =
    ((-1)^d k * (columnDenominator k).leadingCoeff)^(gap k-1) *
      ((-1)^(gap k/2) * (tail k).det) := by
  have e := congrArg Matrix.det (split_matrix hk)
  simp only [det_submatrix_equiv_self, det_mul, det_transpose, lower_det, one_mul, mul_one,
    det_fromBlocks_zero₂₁, head_sign] at e
  rw [← to_hankel hk, det_mul, det_pow, companion_det hk, e]

/-- The two integral determinants agree up to sign, including when both vanish. -/
theorem abs_det (hk : 2 ≤ k) : |(hankel k).det| = |(tail k).det| := by
  rw [signed_det hk]
  simp [abs_mul, Int.isUnit_iff_abs_eq.mp (column_denominator hk).2.2]

section
variable {F : Type*} [Field F]

private theorem blocks_rank {r s : ℕ} (A : Matrix (Fin r) (Fin r) F)
    (B : Matrix (Fin s) (Fin s) F) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow (Fin r) (Fin s) F F
  let M := Matrix.fromBlocks A 0 0 B
  have h : (LinearMap.range M.mulVecLin).map e.toLinearMap =
      LinearMap.range (A.mulVecLin.prodMap B.mulVecLin) := by
    rw [← LinearMap.range_comp]
    have he : e.toLinearMap.comp M.mulVecLin =
        (A.mulVecLin.prodMap B.mulVecLin).comp e.toLinearMap := by
      apply LinearMap.ext
      intro x
      change e (M *ᵥ x) = (A *ᵥ (x ∘ Sum.inl), B *ᵥ (x ∘ Sum.inr))
      simp only [M, fromBlocks_mulVec, zero_mulVec, zero_add, add_zero]
      rfl
    rw [he, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  rw [LinearMap.range_prodMap] at h
  have hr := (Submodule.equivMapOfInjective e.toLinearMap e.injective
    (LinearMap.range M.mulVecLin)).finrank_eq
  rw [h, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod] at hr
  exact hr

/-- After reduction over any field, the original Hankel matrix has the rank of
the smaller matrix plus 3(k−1), even when the degree gap grows modulo a prime. -/
theorem rank (F : Type*) [Field F] (hk : 2 ≤ k) :
    ((Int.castRingHom F).mapMatrix (hankel k)).rank =
      gap k + ((Int.castRingHom F).mapMatrix (tail k)).rank := by
  let f := Int.castRingHom F
  have hC : IsUnit (f.mapMatrix (companion k ^ (gap k-1))).det := by
    rw [← RingHom.map_det, det_pow]
    exact ((companion_unit hk).pow _).map f
  have hL : IsUnit (f.mapMatrix (lower k)).det := by
    rw [← RingHom.map_det, lower_det, map_one]
    exact isUnit_one
  have hT : IsUnit (f.mapMatrix (lower k)ᵀ).det := by
    rw [← RingHom.map_det, det_transpose, lower_det, map_one]
    exact isUnit_one
  have hH : IsUnit (f.mapMatrix (head k)).det := by
    rw [← RingHom.map_det]
    exact (Int.isUnit_iff_abs_eq.mpr (head_det k)).map f
  have e : (f.mapMatrix (lower k) * f.mapMatrix (shifted k 1) *
      f.mapMatrix (lower k)ᵀ).submatrix (splitIndex hk) (splitIndex hk) =
      Matrix.fromBlocks (f.mapMatrix (head k)) 0 0 (f.mapMatrix (tail k)) := by
    rw [← map_mul, ← map_mul]
    ext i j
    change f (((lower k * shifted k 1 * (lower k)ᵀ).submatrix
      (splitIndex hk) (splitIndex hk)) i j) = _
    rw [split_matrix hk]
    cases i <;> cases j <;> simp
  change (f.mapMatrix _).rank = _
  rw [← to_hankel hk, map_mul, rank_mul_eq_right_of_isUnit_det _ _ hC,
    ← rank_mul_eq_right_of_isUnit_det _ _ hL,
    ← rank_mul_eq_left_of_isUnit_det _ _ hT, ← rank_submatrix _ (splitIndex hk) (splitIndex hk),
    e, blocks_rank, Matrix.rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr hH), Fintype.card_fin]

end

/-- The exact least order, evaluated from a Hankel matrix of size d−ℓ. -/
theorem order_iff_rank (hk : 2 ≤ k) (r : ℕ) :
    OrderAtLeast k r ↔ r ≤ gap k + ((Int.castRingHom ℚ).mapMatrix (tail k)).rank := by
  have h : hankelBlock k 0 = (Int.castRingHom ℚ).mapMatrix (hankel k) := by
    ext i j
    simp [hankelBlock, hankel]
  rw [order_iff_hankel_rank hk 0, h, rank ℚ hk]

/-- A determinant test using only terms through index 2d−ℓ−1 for d > ℓ. -/
theorem minimal_iff (hk : 2 ≤ k) :
    OrderAtLeast k (d k) ↔ (tail k).det ≠ 0 := by
  rw [order_iff_hankel hk, ← abs_ne_zero, abs_det hk, abs_ne_zero]

end Reciprocal
end ConjectureLab.ShiftedArraysTable

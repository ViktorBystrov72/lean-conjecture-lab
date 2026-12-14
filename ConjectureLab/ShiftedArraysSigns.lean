module

public import ConjectureLab.ShiftedArraysBlocks
public import ConjectureLab.ShiftedArraysReciprocal
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring

/-! # Leading coefficient of the denominator and signed Hankel determinant

Work in the fixed coordinates of the stable image over the integers.
Two successive determinants of the reflected powers recover the determinant
of the restricted transfer. This calculation does not require cyclicity.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable
open Finset Matrix Window Orbit ColumnSeries Polynomial
open scoped Classical

namespace Hankel

variable {n r : ℕ}

/-- A factorization of the transfer up to a nilpotent summand. -/
theorem drop_nil {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (M : Matrix ι ι ℤ) (A : Matrix ι κ ℤ)
    (B : Matrix κ ι ℤ) (h : (M-A*B)*A = 0) (hz : (M-A*B)*M^r = 0) :
    M.charpolyRev = (B*A).charpolyRev := by
  let N := M-A*B
  have hn : N*A = 0 := h
  have hn' (i : ℕ) : N^(i+1) = N*M^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hm : N^(i+1)*A = 0 := by
        rw [pow_succ, Matrix.mul_assoc, hn, Matrix.mul_zero]
      rw [pow_succ, show N^(i+1) * N = N^(i+1) * M by
        change N^(i+1) * (M-A*B) = _
        rw [Matrix.mul_sub, ← Matrix.mul_assoc, hm, Matrix.zero_mul, sub_zero],
        ih, Matrix.mul_assoc, ← pow_succ]
  have nil : IsNilpotent N := ⟨r+1, (hn' r).trans hz⟩
  have hu : N.charpolyRev = 1 := by
    obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp (isUnit_charpolyRev_of_isNilpotent nil)
    have he := congrArg (Polynomial.eval 0) hc
    rw [eval_C, eval_charpolyRev] at he
    rw [← hc, he, map_one]
  let f : ℤ →+* ℤ[X] := Polynomial.C
  have e : 1 - (X : ℤ[X]) • M.map f =
      (1 - (X : ℤ[X]) • N.map f) * (1 - (X : ℤ[X]) • A.map f * B.map f) := by
    have z : (X : ℤ[X]) • N.map f * ((X : ℤ[X]) • A.map f) = 0 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, hn, Matrix.map_zero _ (map_zero f),
        smul_zero, smul_zero]
    rw [sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, z,
      Matrix.zero_mul, sub_zero, Matrix.smul_mul, ← Matrix.map_mul, sub_sub, ← smul_add,
      ← Matrix.map_add, show A*B+N = M from add_sub_cancel ..]
    exact map_add f
  rw [Matrix.charpolyRev, e, det_mul, show (1 - (X : ℤ[X]) • N.map f).det = 1 from hu,
    one_mul, det_one_sub_mul_comm, Matrix.mul_smul, ← Matrix.map_mul]
  rfl

/-- Select the states that do not begin with the excluded pair. -/
def pick (n : ℕ) : Matrix (Fin (d (n+2))) (State (n+2)) ℤ :=
  (1 : Matrix (State (n+2)) _ ℤ).submatrix (index n) (Equiv.refl _)

def cols (n : ℕ) : Matrix (State (n+2)) (Fin (d (n+2))) ℤ :=
  (1 : Matrix (State (n+2)) _ ℤ).submatrix (Equiv.refl _) (mirror ∘ index n)

private theorem block_mul (n r : ℕ) :
    block n r = pick n * transfer (n+2)^r * cols n := by
  rw [pick, cols, one_submatrix_mul, mul_submatrix_one]
  rfl

/-- An integral lift of the selected coordinates to the stable image. -/
def lift (n : ℕ) : Matrix (State (n+2)) (Fin (d (n+2))) ℤ :=
  transfer (n+2)^(n+2) * cols n * (block n (n+2))⁻¹

theorem pick_lift (n : ℕ) : pick n * lift n = 1 := by
  rw [lift, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← block_mul]
  exact Matrix.mul_nonsing_inv _ (minor_unit n)

private theorem span_pick (hr : (n+2)/2 ≤ r) :
    let f := Int.castRingHom ℚ
    ∃ Z : Matrix (State (n+2)) (Fin (d (n+2))) ℚ,
      Z * (pick n).map f * (transfer (n+2) ^ r).map f = (transfer (n+2) ^ r).map f := by
  intro f
  choose u hz he using fun s : State (n+2) => Stable.remove_pattern ℚ hr (Pi.single s 1)
  refine ⟨Matrix.of fun s i => u s (index n i), ?_⟩
  have e : (transfer (n+2) ^ r).map f = transferOver ℚ (n+2) ^ r :=
    map_pow f.mapMatrix _ _
  rw [Matrix.mul_assoc, ← Matrix.map_mul, pick, one_submatrix_mul]
  rw [← Matrix.submatrix_map, e]
  ext s t
  change ∑ i, u s (index n i) * (transferOver ℚ (n+2) ^ r) (index n i) t = _
  rw [restricted_sum (u s) (hz s) (fun j => (transferOver ℚ (n+2) ^ r) j t)]
  simpa [vecMul, dotProduct, Pi.single_apply] using congrFun (he s) t

theorem projection (hr : (n+2)/2 ≤ r) :
    lift n * pick n * transfer (n+2)^r = transfer (n+2)^r := by
  let f := Int.castRingHom ℚ
  let M := transfer (n+2)
  obtain ⟨Z, hz⟩ := span_pick (n := n) (r := (n+2)/2) le_rfl
  have he (j : ℕ) (hj : (n+2)/2 ≤ j) :
      Z * (pick n).map f * (M^j).map f = (M^j).map f := by
    rw [← Nat.add_sub_of_le hj, pow_add, Matrix.map_mul, ← Matrix.mul_assoc, hz]
  have hZ : (lift n).map f = Z := by
    have h : Z * (pick n).map f * (lift n).map f = (lift n).map f := by
      simp only [lift, Matrix.map_mul, ← Matrix.mul_assoc]
      rw [he _ (by omega)]
    rw [← h, Matrix.mul_assoc, ← Matrix.map_mul, pick_lift]
    simp
  have h : (lift n * pick n * transfer (n+2)^r).map f = (transfer (n+2)^r).map f := by
    rw [Matrix.map_mul, Matrix.map_mul, hZ]
    exact he r hr
  ext i j
  simpa [f] using congrFun (congrFun h i) j

/-- The transfer in the chosen coordinates of the stable image. -/
def restricted (n : ℕ) : Matrix (Fin (d (n+2))) (Fin (d (n+2))) ℤ :=
  pick n * (transfer (n+2) * lift n)

theorem restricted_denominator (n : ℕ) :
    columnDenominator (n+2) = (restricted n).charpolyRev := by
  let M := transfer (n+2)
  let A := M * lift n
  let N := M - A * pick n
  have h : N * M^(n+2) = 0 := by
    have hp : lift n * pick n * M^(n+2) = M^(n+2) := projection (by omega)
    rw [show N = M - M * lift n * pick n from rfl, Matrix.sub_mul, Matrix.mul_assoc M,
      Matrix.mul_assoc M, hp, sub_self]
  have e : N * A = 0 := by
    have h₁ : N * M * M^(n+2) = 0 := by
      rw [Matrix.mul_assoc, ← pow_succ', pow_succ, ← Matrix.mul_assoc, h, Matrix.zero_mul]
    change N * M * transfer (n+2)^(n+2) = 0 at h₁
    simp only [A, lift, ← Matrix.mul_assoc, h₁, Matrix.zero_mul]
  rw [column_determinant (by omega)]
  exact drop_nil M A (pick n) e h

theorem block_succ (hr : (n+2)/2 ≤ r) :
    block n (r+1) = restricted n * block n r := by
  rw [block_mul, block_mul, pow_succ', restricted]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (pick n * _) (lift n),
    Matrix.mul_assoc (pick n * _) (lift n * _), projection hr]

theorem block_congruence (hr : (n+2)/2 ≤ r) :
    block n (r+2) = restricted n * block n r * (restricted n)ᵀ := by
  have ht := congrArg Matrix.transpose (block_succ hr)
  rw [block_symmetric, transpose_mul, block_symmetric] at ht
  rw [block_succ (n := n) (r := r+1) (by omega), ht, ← Matrix.mul_assoc]

private theorem det_restricted (n : ℕ) :
    (restricted n).det = (-1)^d (n+2) * recurrenceCoeff (n+2) 0 := by
  have e := denominator_coeff (n+2) (d (n+2))
  rw [restricted_denominator, ite_eq_left le_rfl, Nat.sub_self,
    ← Matrix.reverse_charpoly, coeff_reverse, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin, revAt_le le_rfl, Nat.sub_self] at e
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, e]

theorem restricted_unit (n : ℕ) : IsUnit (restricted n).det := by
  rw [det_restricted]
  exact (isUnit_one.neg.pow _).mul (stable_recurrence (by omega)).2.1

private theorem block_repeat (hr : (n+2)/2 ≤ r) :
    (block n (r+2)).det = (block n r).det := by
  rw [block_congruence hr, det_mul, det_mul, det_transpose]
  rcases Int.isUnit_iff.mp (restricted_unit n) with e | e <;> simp [e]

private theorem parity (n : ℕ) : (-1 : ℤ)^d (n+2) = if n = 0 then -1 else 1 := by
  cases n with
  | zero => decide
  | succ n =>
    have h : d (n+1+2) = d (n+2) * 2 := by simp [d, pow_succ, mul_assoc]
    rw [h, Nat.mul_comm, pow_mul]
    norm_num

theorem block_sign (n : ℕ) :
    (block n (n+2)).det = if n = 0 ∨ n = 2 then -1 else 1 := by
  match n with
  | 0 => exact base_two.2
  | 1 => rw [block_repeat (n := 1) (r := 1) (by omega)]; exact base_three
  | j+2 =>
    rw [block_repeat (by omega), block_two, parity]
    simp

private theorem previous_sign (n : ℕ) :
    (block n (n+1)).det = if n = 1 then -1 else 1 := by
  cases n with
  | zero => exact base_two.1
  | succ j =>
    rw [block_one, parity]
    simp

private theorem constant_sign (n : ℕ) :
    recurrenceCoeff (n+2) 0 = if n = 1 ∨ n = 2 then -1 else 1 := by
  have h := congrArg Matrix.det (block_succ (n := n) (r := n+1) (by omega))
  rw [block_sign, det_mul, previous_sign, det_restricted, parity] at h
  split_ifs at h ⊢ <;> simp_all

/-- The sign is determined even if the square vanishes. The same chosen
coordinates work at every nonnegative shift. -/
theorem signed_square (n s : ℕ) :
    (hankel (n+2)).det =
      (if n+2 = 2 ∨ n+2 = 4 then -1 else 1) * (fixedOrbit n s).det ^ 2 := by
  rw [← Reciprocal.fixed_square]
  have h := det_product n
  change (hankel (n+2)).det * (block n (n+2)).det = _ at h
  rw [block_sign] at h
  have hn := sq_nonneg (Krylov (n+2) * (form (n+2)).submatrix id (index n)).det
  split_ifs at h ⊢
  · rw [abs_of_nonpos (by rw [mul_neg_one] at h; omega)]
    ring
  · omega
  · omega
  · rw [abs_of_nonneg (by rw [mul_one] at h; omega), one_mul]

end Hankel

/-- The sign of the highest coefficient of Q, before any cancellation. -/
theorem column_leading_sign {k : ℕ} (hk : 2 ≤ k) :
    (columnDenominator k).leadingCoeff = if k = 3 ∨ k = 4 then -1 else 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n+2 := ⟨k-2, by omega⟩
  rw [leadingCoeff, (column_denominator hk).1, denominator_coeff, ite_eq_left le_rfl,
    Nat.sub_self, Hankel.constant_sign]
  split_ifs <;> omega

/-- The smaller Hankel determinant has a sign of its own, including
the empty cases k = 2, 3. -/
theorem Reciprocal.signed_square (n s : ℕ) :
    (Reciprocal.tail (n+2)).det =
      (if n+2 ≤ 4 then -1 else 1) * (-1)^(gap (n+2)/2) * (Hankel.fixedOrbit n s).det ^ 2 := by
  have h := Reciprocal.signed_det (k := n+2) (by omega)
  have e : ((-1 : ℤ)^d (n+2) * (columnDenominator (n+2)).leadingCoeff)^(gap (n+2)-1) =
      if n = 1 then -1 else 1 := by
    rw [Hankel.parity, column_leading_sign (by omega)]
    match n with
    | 0 | 1 | 2 => norm_num [gap]
    | n+3 => simp
  rw [e, Hankel.signed_square n s] at h
  let a : ℤ := (-1)^(gap (n+2)/2)
  have ha : a * a = 1 := by
    unfold a
    rw [← sq, pow_right_comm]
    norm_num
  have h' := congrArg (a * ·) h
  change a * _ = a * ((if n = 1 then -1 else 1) * (a * _)) at h'
  change _ = _ * a * _
  split_ifs at h' ⊢ <;> try omega
  all_goals
    simp only [one_mul, mul_neg, ← mul_assoc, ha, neg_mul] at h' ⊢
    omega

end ConjectureLab.ShiftedArraysTable

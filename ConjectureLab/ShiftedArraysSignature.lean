module

public import ConjectureLab.ShiftedArraysSigns
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Real signature of the stable form in A250351

The two extreme suffixes give a form isometric to its negative.
The two mixed suffixes give copies of the same form at width k−2.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable.Hankel
open Matrix QuadraticMap
open scoped Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private def diff {M : Type} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M) : ℤ :=
  (sigPos Q : ℤ) - sigNeg Q

private theorem eq_diff {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module ℝ M] [Module ℝ N] {Q : QuadraticForm ℝ M} {Q' : QuadraticForm ℝ N}
    (h : Q.Equivalent Q') : diff Q = diff Q' := by
  rw [diff, diff, h.sigPos_eq, h.sigNeg_eq]

private theorem sum_count (f : ι → ℝ) (g : κ → ℝ) (p : ℝ → Prop) :
    {i | p (Sum.elim f g i)}.ncard = {i | p (f i)}.ncard + {i | p (g i)}.ncard := by
  have e : {i | p (Sum.elim f g i)} =
      Sum.inl '' {i | p (f i)} ∪ Sum.inr '' {i | p (g i)} := by
    ext (i|i) <;> simp
  rw [e, Set.ncard_union_eq Set.disjoint_image_inl_image_inr,
    Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_image_of_injective _ Sum.inr_injective]

private theorem diff_add (Q : QuadraticForm ℝ (ι → ℝ)) (R : QuadraticForm ℝ (κ → ℝ)) :
    diff (Q.prod R) = diff Q + diff R := by
  obtain ⟨f, hf⟩ := QuadraticForm.equivalent_weightedSumSquares Q
  obtain ⟨g, hg⟩ := QuadraticForm.equivalent_weightedSumSquares R
  have e : (weightedSumSquares ℝ (Sum.elim f g)).Equivalent
      ((weightedSumSquares ℝ f).prod (weightedSumSquares ℝ g)) := by
    refine ⟨⟨LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ, ?_⟩⟩
    intro x
    rw [QuadraticMap.prod_apply, weightedSumSquares_apply, weightedSumSquares_apply, weightedSumSquares_apply,
      Fintype.sum_sum_type]
    rfl
  rw [eq_diff (hf.prod hg), ← eq_diff e, eq_diff hf, eq_diff hg]
  simp only [diff, QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares,
    sum_count f g (0 < ·), sum_count f g (· < 0), Nat.cast_add]
  ring

variable [DecidableEq ι] [DecidableEq κ]

private abbrev realForm (A : Matrix ι ι ℤ) :=
  (A.map (Int.castRingHom ℝ)).toQuadraticForm'

/-- Number of positive squares minus number of negative squares over the reals. -/
def signature (A : Matrix ι ι ℤ) : ℤ :=
  (sigPos (A.map (Int.castRingHom ℝ)).toQuadraticForm' : ℤ) -
    sigNeg (A.map (Int.castRingHom ℝ)).toQuadraticForm'

private theorem eval_form (A : Matrix ι ι ℤ) (x : ι → ℝ) :
    realForm A x = x ⬝ᵥ (A.map (Int.castRingHom ℝ)) *ᵥ x :=
  Matrix.toLinearMap₂'_apply' _ _ _

private theorem sig_reindex (e : κ ≃ ι) (A : Matrix ι ι ℤ) :
    signature (A.submatrix e e) = signature A := by
  have h : (realForm A).Equivalent (realForm (A.submatrix e e)) := by
    refine ⟨⟨LinearEquiv.funCongrLeft ℝ ℝ e, ?_⟩⟩
    intro x
    rw [eval_form, eval_form, ← Matrix.submatrix_map, submatrix_mulVec_equiv]
    change (x ∘ e) ⬝ᵥ (((A.map (Int.castRingHom ℝ)) *ᵥ ((x ∘ e) ∘ e.symm)) ∘ e) = _
    have hu : (x ∘ e) ∘ e.symm = x := by
      funext i; exact congrArg x (e.apply_symm_apply i)
    rw [hu]
    exact Equiv.sum_comp e (fun i => x i * ((A.map (Int.castRingHom ℝ)) *ᵥ x) i)
  exact (eq_diff h).symm

private theorem sig_congr (T A : Matrix ι ι ℤ) (h : IsUnit T.det) :
    signature (T * A * Tᵀ) = signature A := by
  let f := Int.castRingHom ℝ
  have hu : IsUnit (Tᵀ.map f) := by
    change IsUnit (f.mapMatrix Tᵀ)
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, det_transpose]
    exact h.map f
  have e : (realForm (T * A * Tᵀ)).Equivalent (realForm A) := by
    refine ⟨⟨(Tᵀ.map f).toLinearEquiv' hu.invertible, ?_⟩⟩
    intro x
    rw [eval_form, eval_form, Matrix.map_mul, Matrix.map_mul]
    change (T.map f)ᵀ *ᵥ x ⬝ᵥ (A.map f) *ᵥ ((T.map f)ᵀ *ᵥ x) =
      x ⬝ᵥ (T.map f * A.map f * (T.map f)ᵀ) *ᵥ x
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, mulVec_transpose]
  exact eq_diff e

private theorem sig_add (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    signature (fromBlocks A 0 0 B) = signature A + signature B := by
  have h : (realForm (fromBlocks A 0 0 B)).Equivalent ((realForm A).prod (realForm B)) := by
    refine ⟨⟨LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ, ?_⟩⟩
    intro x
    rw [QuadraticMap.prod_apply, eval_form, eval_form, eval_form]
    simp [dotProduct, mulVec, Fintype.sum_sum_type]
  exact (eq_diff h).trans (diff_add _ _)

private theorem sig_neg (A : Matrix ι ι ℤ) : signature (-A) = -signature A := by
  have e : realForm (-A) = -realForm A := by
    ext x
    rw [eval_form, neg_apply, eval_form, Matrix.map_neg, neg_mulVec, dotProduct_neg]
    exact map_neg _
  change diff (realForm (-A)) = -diff (realForm A)
  rw [e, diff, diff, sigPos_neg, sigNeg_neg]
  ring

/-- Completing the square in the lower block, using a unimodular change of basis. -/
private theorem schur (A : Matrix ι ι ℤ) (B : Matrix ι κ ℤ) (D : Matrix κ κ ℤ)
    (hd : Dᵀ = D) (hu : IsUnit D.det) :
    signature (fromBlocks A B Bᵀ D) = signature (A - B * D⁻¹ * Bᵀ) + signature D := by
  let _ : Invertible D := ((Matrix.isUnit_iff_isUnit_det D).mpr hu).invertible
  let T : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ := fromBlocks 1 (B * D⁻¹) 0 1
  have ht : Tᵀ = fromBlocks 1 0 (D⁻¹ * Bᵀ) 1 := by
    unfold T
    rw [fromBlocks_transpose, transpose_one, transpose_zero, transpose_mul,
      transpose_nonsing_inv, hd, transpose_one]
  have h : IsUnit T.det := by simp [T]
  rw [fromBlocks_eq_of_invertible₂₂, invOf_eq_nonsing_inv, ← ht, sig_congr T _ h, sig_add]

/-- The crossed block is isometric to its negative. -/
private theorem crossed_zero (E X : Matrix ι ι ℤ)
    (he : Eᵀ = E) (hx : Xᵀ = X) (hu : IsUnit E.det) :
    signature (fromBlocks 0 E E X) = 0 := by
  let Z := -(X * E⁻¹)
  have h : Z * E = -X := by rw [show Z = -(X * E⁻¹) from rfl, Matrix.neg_mul,
    nonsing_inv_mul_cancel_right _ _ hu]
  have h' := congrArg Matrix.transpose h
  rw [transpose_mul, he, transpose_neg X, hx] at h'
  let T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks (-1) 0 Z 1
  have ht : IsUnit T.det := by
    rw [show T = fromBlocks (-1) 0 Z 1 from rfl, det_fromBlocks_zero₁₂, det_neg, det_one,
      mul_one, mul_one]
    exact isUnit_one.neg.pow _
  have hh : T * fromBlocks 0 E E X * Tᵀ = -fromBlocks 0 E E X := by
    simp [T, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, h, h']
  have e := sig_congr T (fromBlocks 0 E E X) ht
  rw [hh, sig_neg] at e
  omega

private theorem four_signature (E X A B C D : Matrix ι ι ℤ)
    (he : Eᵀ = E) (hu : IsUnit E.det)
    (hs : (fromBlocks (fromBlocks 0 E E X) (fromBlocks 0 0 A B)
      (fromBlocks 0 C 0 D) (fromBlocks E 0 0 E))ᵀ =
      fromBlocks (fromBlocks 0 E E X) (fromBlocks 0 0 A B)
        (fromBlocks 0 C 0 D) (fromBlocks E 0 0 E)) :
    signature (fromBlocks (fromBlocks 0 E E X) (fromBlocks 0 0 A B)
      (fromBlocks 0 C 0 D) (fromBlocks E 0 0 E)) = 2 * signature E := by
  let T := fromBlocks E 0 0 E
  let U := fromBlocks (0 : Matrix ι ι ℤ) 0 A B
  have ht : Tᵀ = T := by simp [T, fromBlocks_transpose, he]
  have ht' : IsUnit T.det := by rw [det_fromBlocks_zero₂₁]; exact hu.mul hu
  rw [fromBlocks_transpose, fromBlocks_inj] at hs
  have hb : Uᵀ = fromBlocks 0 C 0 D := hs.2.2.1
  let P := U * T⁻¹ * Uᵀ
  have hp : Pᵀ = P := by
    simp only [P, transpose_mul, transpose_transpose, transpose_nonsing_inv, ht, Matrix.mul_assoc]
  obtain ⟨Y, hy⟩ : ∃ Y : Matrix ι ι ℤ, P = fromBlocks 0 0 0 Y := by
    unfold P
    rw [hb, ← fromBlocks_toBlocks T⁻¹]
    simp only [U, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero]
    exact ⟨_, rfl⟩
  rw [hy, fromBlocks_transpose, fromBlocks_inj] at hp
  have hx : Xᵀ = X := by
    have e := hs.1
    rw [fromBlocks_transpose, fromBlocks_inj] at e
    exact e.2.2.2
  have h : fromBlocks 0 E E X - U * T⁻¹ * Uᵀ = fromBlocks 0 E E (X-Y) := by
    change fromBlocks 0 E E X - P = _
    rw [hy]
    ext (i|i) (j|j) <;> simp
  rw [← hb, schur _ _ T ht ht', h, crossed_zero E _ he
    (by rw [transpose_sub, hx, hp.2.2.2]) hu, zero_add]
  rw [show T = fromBlocks E 0 0 E from rfl, sig_add, two_mul]

private def signs : Matrix (Fin 3) (Fin 3) ℤ := !![1,0,0; 0,1,0; 0,0,-1]

private theorem signs_value : signature signs = 1 := by
  let w : Fin 3 → ℝ := ![1,1,-1]
  have hw : realForm signs = weightedSumSquares ℝ w := by
    ext x
    rw [eval_form, weightedSumSquares_apply]
    simp [dotProduct, mulVec, Fin.sum_univ_three, w, signs]
  have h₁ : {i | 0 < w i} = ({0,1} : Set (Fin 3)) := by
    ext i; fin_cases i <;> norm_num [w]
  have h₂ : {i | w i < 0} = ({2} : Set (Fin 3)) := by
    ext i; fin_cases i <;> norm_num [w]
  change diff (realForm signs) = _
  rw [hw, diff, QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares,
    h₁, h₂, Set.ncard_pair (by decide), Set.ncard_singleton]
  norm_num

private theorem three_value (T A : Matrix (Fin 3) (Fin 3) ℤ) (ht : T.det = 1 ∨ T.det = -1)
    (h : T * A * Tᵀ = signs) : signature A = 1 := by
  rw [← sig_congr T A (Int.isUnit_iff.mpr ht), h, signs_value]

private theorem two_signature : signature (block 0 2) = 1 := by
  obtain ⟨e, _, he⟩ := two_entries
  rw [← sig_reindex e, he]
  apply three_value !![0,-1,1; -1,1,-1; -1,0,1]
  · rw [det_fin_three]; decide +kernel
  · ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> decide +kernel

private theorem three_signature : signature (block 1 1) = 2 := by
  obtain ⟨e, T, ht, he⟩ := three_blocks
  rw [← sig_reindex e, he, sig_congr T _ (by rw [ht]; exact isUnit_one), sig_add]
  change _ + _ = (1 : ℤ) + 1
  apply congrArg₂ (· + ·)
  · apply three_value !![0,0,-1; -1,1,0; -1,0,1]
    · rw [det_fin_three]; decide +kernel
    · ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> decide +kernel
  · apply three_value !![0,0,-1; 0,-1,1; -1,1,-1]
    · rw [det_fin_three]; decide +kernel
    · ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> decide +kernel

private theorem double_signature (n : ℕ) :
    signature (block (n+2) (n+2)) = 2 * signature (block n (n+2)) := by
  obtain ⟨e, X, A, B, C, D, he⟩ := four_split n
  rw [← sig_reindex e, he]
  apply four_signature _ _ _ _ _ _ (block_symmetric _ _) (minor_unit n)
  rw [← he, transpose_submatrix, block_symmetric]

/-- Real signature of the form at width n+2 in the stable coordinates.
No assertion of nonsingularity of the Hankel matrix is needed. -/
theorem stable_signature (n : ℕ) :
    signature (block n (n+2)) = 2^((n+1)/2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact two_signature
    | 1 =>
      rw [block_congruence (n := 1) (r := 1) (by omega),
        sig_congr _ _ (restricted_unit 1)]
      exact three_signature
    | i+2 =>
      rw [block_congruence (n := i+2) (r := i+2) (by omega),
        sig_congr _ _ (restricted_unit _), double_signature, ih i (by omega),
        show (i+2+1)/2 = (i+1)/2+1 by omega, pow_succ']

end ConjectureLab.ShiftedArraysTable.Hankel

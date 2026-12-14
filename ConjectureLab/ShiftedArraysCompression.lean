module

public import ConjectureLab.ShiftedArraysSigns
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.Ring

/-! # The numerator as the characteristic determinant of a compression

The first ℓ orbit vectors and the corresponding rows have a unimodular
pairing. A rank-one change of the transfer makes the first ℓ rows a
nilpotent chain while leaving the compression unchanged.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable
open Finset Matrix Window Orbit ColumnSeries Hankel
open scoped Classical

namespace Compression

section Resolvent

variable {ι : Type} [Fintype ι] [DecidableEq ι]
open PowerSeries

local notation "cℤ" => (C : ℤ →+* PowerSeries ℤ)

private def resolvent (S : Matrix ι ι ℤ) (x : Matrix ι Unit ℤ) :
    Matrix ι Unit (PowerSeries ℤ) :=
  Matrix.of fun i j => PowerSeries.mk fun t => (S^t * x) i j

private theorem coeff_prod {κ : Type} (S : Matrix ι ι ℤ) (x : Matrix ι Unit ℤ)
    (w : Matrix κ ι ℤ) (t : ℕ) (i : κ) (j : Unit) :
    coeff t ((w.map cℤ * resolvent S x) i j) = (w * (S^t * x)) i j := by
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, coeff_C_mul, resolvent, of_apply,
    coeff_mk]

private theorem resolvent_eq (S : Matrix ι ι ℤ) (x : Matrix ι Unit ℤ) :
    (1 - (X : PowerSeries ℤ) • S.map cℤ) * resolvent S x = x.map cℤ := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  refine Matrix.ext fun i j => PowerSeries.ext fun t => ?_
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub, Matrix.map_apply]
  cases t with
  | zero => simp [coeff_zero_X_mul, resolvent]
  | succ t =>
    rw [coeff_succ_X_mul, coeff_prod, ← Matrix.mul_assoc, ← pow_succ']
    rw [coeff_C]
    simp [resolvent]

private theorem coe_det (S : Matrix ι ι ℤ) :
    (S.charpolyRev : PowerSeries ℤ) = (1 - (X : PowerSeries ℤ) • S.map cℤ).det := by
  rw [Matrix.charpolyRev, ← Polynomial.coeToPowerSeries.ringHom_apply, RingHom.map_det]
  apply congrArg Matrix.det
  refine Matrix.ext fun i j => ?_
  simp [Matrix.one_apply, apply_ite]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_intCast]

private theorem determinant (S : Matrix ι ι ℤ) (x : Matrix ι Unit ℤ)
    (w : Matrix Unit ι ℤ) :
    ((S - x * w).charpolyRev : PowerSeries ℤ) =
      (S.charpolyRev : PowerSeries ℤ) *
        (1 + X * (w.map cℤ * resolvent S x) () ()) := by
  have h : 1 - (X : PowerSeries ℤ) • (S - x * w).map cℤ =
      (1 - (X : PowerSeries ℤ) • S.map cℤ) * (1 + (X : PowerSeries ℤ) • resolvent S x * w.map cℤ) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_smul, resolvent_eq,
      Matrix.smul_mul, ← Matrix.map_mul, Matrix.map_sub _ (map_sub cℤ),
      smul_sub, sub_sub_eq_add_sub, add_sub_right_comm]
  rw [coe_det, h, Matrix.det_mul, det_one_add_mul_comm, det_unique (n := Unit), coe_det, Matrix.mul_smul]
  simp

end Resolvent

/-- Choose an integral basis of the kernel and its dual coordinates,
along the specified complementary summand. -/
private theorem split_kernel {d g : ℕ} (O : Matrix (Fin g) (Fin d) ℤ)
    (T : Matrix (Fin d) (Fin g) ℤ) (h : O * T = 1) :
    ∃ (Y : Matrix (Fin d) (Fin (d-g)) ℤ) (Z : Matrix (Fin (d-g)) (Fin d) ℤ),
      Z * Y = 1 ∧ Y * Z = 1 - T * O := by
  let K := O.mulVecLin.ker
  have hs : O.mulVecLin.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro u
    refine ⟨T *ᵥ u, ?_⟩
    change O *ᵥ T *ᵥ u = u
    rw [mulVec_mulVec, h, one_mulVec]
  have hk : Module.finrank ℤ K = d - g := by
    have e := O.mulVecLin.finrank_range_add_finrank_ker
    rw [hs, finrank_top, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin] at e
    unfold K
    omega
  let b := (Module.finBasisOfFinrankEq ℤ K hk).equivFun
  let p := 1 - T * O
  have hp (u : Fin d → ℤ) : p.mulVecLin u ∈ K := by
    change O *ᵥ p *ᵥ u = 0
    rw [mulVec_mulVec, show O * p = 0 by
      rw [show p = 1 - T * O from rfl, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        h, Matrix.one_mul, sub_self], zero_mulVec]
  let Y := LinearMap.toMatrix' (K.subtype.comp b.symm.toLinearMap)
  let Z := LinearMap.toMatrix' (b.toLinearMap.comp (p.mulVecLin.codRestrict K hp))
  refine ⟨Y, Z, ?_, ?_⟩
  · apply Matrix.mulVec_injective
    funext u
    rw [← mulVec_mulVec, one_mulVec]
    unfold Y Z
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    change b ⟨p *ᵥ (b.symm u).val, _⟩ = u
    rw [show (⟨p *ᵥ (b.symm u).val, hp _⟩ : K) = b.symm u by
      apply Subtype.ext
      have e : O *ᵥ (b.symm u).val = 0 := (b.symm u).property
      change (1 - T * O) *ᵥ (b.symm u).val = (b.symm u).val
      rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, e, mulVec_zero, sub_zero],
      b.apply_symm_apply]
  · apply Matrix.mulVec_injective
    funext u
    rw [← mulVec_mulVec]
    unfold Y Z
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    change (b.symm (b ⟨p *ᵥ u, hp u⟩)).val = _
    rw [b.symm_apply_apply]

/-- Row and reflected column associated to the (k−2)-nd preimage. -/
def row (k : ℕ) : Matrix Unit (State k) ℤ :=
  Matrix.of fun _ s => vec k (back k (k-2)) s

def col (k : ℕ) : Matrix (State k) Unit ℤ :=
  Matrix.of fun s _ => vec k (back k (k-2)) (mirror s)

/-- The vectors in the fixed coordinates on the stable image, k = n+2. -/
def input (n : ℕ) := pick n * col (n+2)
def output (n : ℕ) := row (n+2) * lift n

private theorem lift_input (n : ℕ) : lift n * input n = col (n+2) := by
  let k := n+2
  obtain ⟨q,hq⟩ := stable_back (k := k) (by unfold k; omega)
  let y : Matrix (State k) Unit ℤ := Matrix.of fun s _ => vec k q (mirror s)
  have h : col k = transfer k^(k/2) * y := by
    refine Matrix.ext fun i j => ?_
    change vec k (back k (k-2)) (mirror i) = _
    rw [hq, vec_steps _ (by unfold k; omega), Matrix.mul_apply,
      ← Equiv.sum_comp (dual k) (fun s => (transfer k^(k/2)) i s * y s j)]
    simp only [vecMul, dotProduct, dual, Equiv.coe_fn_mk, y, of_apply, mirror_mirror]
    exact sum_congr rfl fun t _ => by
      rw [show (transfer k^(k/2)) t (mirror i) = (transfer k^(k/2)) i (mirror t) by
        simpa using (power_mirror (k/2) t (mirror i)).symm, mul_comm]
  rw [input, ← Matrix.mul_assoc, h, ← Matrix.mul_assoc, projection le_rfl]

private theorem intertwine (n : ℕ) : lift n * restricted n = transfer (n+2) * lift n := by
  rw [restricted, ← Matrix.mul_assoc, ← Matrix.mul_assoc, lift]
  let M := transfer (n+2)
  have e : lift n * pick n * M * M^(n+2) = M * M^(n+2) := by
    rw [Matrix.mul_assoc, ← pow_succ', projection (by omega)]
  simp only [← Matrix.mul_assoc]
  unfold lift M at e
  rw [e]

theorem moments (n i : ℕ) :
    (output n * (restricted n)^i * input n) () () = moment (n+2) (i+1) := by
  have he : lift n * (restricted n)^i * input n = transfer (n+2)^i * col (n+2) := by
    induction i with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.one_mul, lift_input]
    | succ i ih =>
      rw [Matrix.mul_assoc] at ih
      rw [pow_succ', ← Matrix.mul_assoc, intertwine, Matrix.mul_assoc, Matrix.mul_assoc, ih,
        pow_succ', Matrix.mul_assoc]
  rw [Matrix.mul_assoc] at he
  rw [output, Matrix.mul_assoc, Matrix.mul_assoc, he, ← Matrix.mul_assoc, moment,
    Function.iterate_succ_apply, show n+2-1 = n+2-2+1 by omega, step_back (by omega),
    ← adjoint_pow _ _ (by omega), bracket, vec_steps _ (by omega)]
  rfl

/-- The first ℓ columns and the first ℓ rows of the two orbits. -/
def firstCols (n : ℕ) : Matrix (Fin (d (n+2))) (Fin (gap (n+2))) ℤ :=
  Matrix.of fun i j => ((restricted n)^j.val * input n) i ()

def firstRows (n : ℕ) : Matrix (Fin (gap (n+2))) (Fin (d (n+2))) ℤ :=
  Matrix.of fun i j => (output n * (restricted n)^i.val) () j

private theorem pairing (n : ℕ) (i j : Fin (gap (n+2))) :
    (firstRows n * firstCols n) i j = moment (n+2) (i.val+j.val+1) := by
  rw [← moments, pow_add, ← Matrix.mul_assoc, Matrix.mul_assoc (output n * _)]
  rfl

theorem pairing_unit (n : ℕ) : IsUnit (firstRows n * firstCols n).det := by
  let A := (firstRows n * firstCols n).submatrix (Equiv.refl _) Fin.revPerm
  have h (i j : Fin (gap (n+2))) :
      A i j = moment (n+2) (i.val+(gap (n+2)-(j.val+1))+1) := by
    change (firstRows n * firstCols n) i j.rev = _
    rw [pairing, Fin.val_rev]
  have ht : A.IsLowerTriangular := by
    intro i j hij
    have : i.val < j.val := hij
    rw [h]
    exact moment_vanish (by omega) (by omega) (by change _ < gap (n+2); omega)
  have hi (i : Fin (gap (n+2))) : A i i = 1 := by
    rw [h, show i.val+(gap (n+2)-(i.val+1))+1 = 0+gap (n+2) by omega,
      gap, moment_count (by omega), empty_count, Int.ofNat_one]
  rw [Int.isUnit_iff_abs_eq, ← Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl _) Fin.revPerm]
  change |A.det| = _
  rw [det_of_isLowerTriangular _ ht]
  simp [hi]

/-- The first ℓ columns normalized to be dual to the first ℓ rows. -/
def sectionCols (n : ℕ) := firstCols n * (firstRows n * firstCols n)⁻¹

/-- Project onto the kernel of the first ℓ rows along the first ℓ columns. -/
def project (n : ℕ) := 1 - sectionCols n * firstRows n

/-- Integral coordinates on the complement of dimension d − ℓ. -/
def IsComplement (n : ℕ)
    (Y : Matrix (Fin (d (n+2))) (Fin (Reciprocal.size (n+2))) ℤ)
    (Z : Matrix (Fin (Reciprocal.size (n+2))) (Fin (d (n+2))) ℤ) : Prop :=
  Z * Y = 1 ∧ Y * Z = project n

private theorem right_inverse (n : ℕ) : firstRows n * sectionCols n = 1 := by
  rw [sectionCols, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (pairing_unit n)]

theorem complement (n : ℕ) : ∃ Y Z, IsComplement n Y Z := by
  obtain ⟨Y, Z, h₁, h₂⟩ := split_kernel _ _ (right_inverse n)
  exact ⟨Y, Z, h₁, h₂⟩

variable {n : ℕ}
  {Y : Matrix (Fin (d (n+2))) (Fin (Reciprocal.size (n+2))) ℤ}
  {Z : Matrix (Fin (Reciprocal.size (n+2))) (Fin (d (n+2))) ℤ}

theorem IsComplement.rows (h : IsComplement n Y Z) : firstRows n * Y = 0 := by
  have hz : firstRows n * project n = 0 := by
    rw [project, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, right_inverse,
      Matrix.one_mul, sub_self]
  rw [← h.2, ← Matrix.mul_assoc] at hz
  rw [← Matrix.mul_one (firstRows n * Y), ← h.1, ← Matrix.mul_assoc,
    hz, Matrix.zero_mul]

theorem IsComplement.cols (h : IsComplement n Y Z) : Z * firstCols n = 0 := by
  have hz : project n * firstCols n = 0 := by
    rw [project, Matrix.sub_mul, Matrix.one_mul, sectionCols, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (pairing_unit n), Matrix.mul_one, sub_self]
  rw [← h.2, Matrix.mul_assoc] at hz
  rw [← Matrix.one_mul (Z * firstCols n), ← h.1, Matrix.mul_assoc, hz, Matrix.mul_zero]

private theorem zero_input (h : IsComplement n Y Z) : Z * input n = 0 := by
  let i : Fin (gap (n+2)) := ⟨0, by unfold gap; omega⟩
  refine Matrix.ext fun j t => ?_
  have he := congrFun (congrFun h.cols j) i
  cases t
  rw [Matrix.mul_apply, Matrix.zero_apply] at he ⊢
  simpa [firstCols, i] using he

/-- The modification acts by a nilpotent shift on the first ℓ rows. -/
def update (n : ℕ) := restricted n - input n * (output n * restricted n^gap (n+2))

private theorem advance (n i : ℕ) (hi : i+1 ≤ gap (n+2)) :
    output n * restricted n^i * update n =
      if i+1 = gap (n+2) then 0 else output n * restricted n^(i+1) := by
  have e : output n * restricted n^i * input n =
      if i+1 = gap (n+2) then 1 else 0 := by
    refine Matrix.ext fun a b => ?_
    cases a
    cases b
    rw [moments]
    split
    next h => rw [h, show gap (n+2) = 0 + 3*(n+2-1) by simp [gap],
      moment_count (by omega), empty_count]; simp
    next h => rw [moment_vanish (by omega) (by omega) (by change _ < gap (n+2); omega)]
              rfl
  rw [update, Matrix.mul_sub, ← Matrix.mul_assoc (output n * _) (input n), e,
    Matrix.mul_assoc, ← pow_succ]
  split
  next h => rw [h, Matrix.one_mul, sub_self]
  next => rw [Matrix.zero_mul, sub_zero]

private theorem nil (n : ℕ) : firstRows n * update n ^ gap (n+2) = 0 := by
  have h (t i : ℕ) (hi : i < gap (n+2)) (ht : gap (n+2) ≤ i+t) :
      output n * restricted n^i * update n^t = 0 := by
    induction t generalizing i with
    | zero => omega
    | succ t ih =>
      rw [pow_succ', ← Matrix.mul_assoc, advance _ _ hi]
      split
      · rw [Matrix.zero_mul]
      · exact ih _ (by omega) (by omega)
  refine Matrix.ext fun i j => ?_
  exact congrFun (congrFun (h _ i.val i.isLt (Nat.le_add_left _ _)) ()) j

private theorem invariant (h : IsComplement n Y Z) :
    firstRows n * (update n * Y) = 0 := by
  have e (i : ℕ) (hi : i < gap (n+2)) : output n * restricted n^i * Y = 0 := by
    refine Matrix.ext fun a b => ?_
    cases a
    exact congrFun (congrFun h.rows ⟨i,hi⟩) b
  refine Matrix.ext fun i j => ?_
  change (output n * restricted n^i.val * (update n * Y)) () j = _
  rw [← Matrix.mul_assoc, advance _ _ i.isLt]
  split
  · rw [Matrix.zero_mul]; rfl
  · rw [e _ (by omega)]; rfl

/-- The compression in the chosen basis of the complement. -/
def core (Y : Matrix (Fin (d (n+2))) (Fin (Reciprocal.size (n+2))) ℤ)
    (Z : Matrix (Fin (Reciprocal.size (n+2))) (Fin (d (n+2))) ℤ) := Z * restricted n * Y

private theorem updated_core (h : IsComplement n Y Z) :
    Z * (update n * Y) = core Y Z := by
  unfold update core
  rw [← Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc, zero_input h,
    Matrix.zero_mul, sub_zero]

private theorem update_det (n : ℕ) :
    ((update n).charpolyRev : PowerSeries ℤ) =
      (columnDenominator (n+2) : PowerSeries ℤ) * columnSeries (n+2) := by
  rw [update, determinant, restricted_denominator]
  apply congrArg (((restricted n).charpolyRev : PowerSeries ℤ) * ·)
  apply PowerSeries.ext
  intro t
  cases t with
  | zero => simp [columnSeries, empty_count]
  | succ t =>
    rw [map_add, PowerSeries.coeff_succ_X_mul, coeff_prod, ← Matrix.mul_assoc,
      Matrix.mul_assoc (output n), ← pow_add, moments, columnSeries, PowerSeries.coeff_mk,
      show gap (n+2) + t + 1 = t+1+3*(n+2-1) by unfold gap; omega,
      moment_count (by omega)]
    simp

/-- The same integral compression works before any common factor is removed. -/
theorem numerator (h : IsComplement n Y Z) :
    (columnDenominator (n+2) : PowerSeries ℤ) * columnSeries (n+2) =
      ((core Y Z).charpolyRev : PowerSeries ℤ) := by
  let B := update n
  have e : B - B * Y * Z = B * sectionCols n * firstRows n := by
    rw [Matrix.mul_assoc, h.2, project, Matrix.mul_sub, Matrix.mul_one,
      sub_sub_cancel, ← Matrix.mul_assoc]
  have hz : (B - B * Y * Z) * B^gap (n+2) = 0 := by
    rw [e, Matrix.mul_assoc, nil, Matrix.mul_zero]
  have hu : (B - B * Y * Z) * (B * Y) = 0 := by
    rw [e, Matrix.mul_assoc, invariant h, Matrix.mul_zero]
  rw [← update_det, drop_nil B (B * Y) Z hu hz, updated_core h]

private theorem inverse (n j : ℕ) :
    -Reciprocal.coeff (n+2) (j+1) =
      ((output n * restricted n^gap (n+2)) * (update n^j * input n)) () () := by
  let w := output n * restricted n^gap (n+2)
  let G := 1 + PowerSeries.X *
    ((-w).map (PowerSeries.C : ℤ →+* PowerSeries ℤ) * resolvent (update n) (input n)) () ()
  have he : update n - input n * -w = restricted n := by
    rw [Matrix.mul_neg, sub_neg_eq_add, update, sub_add_cancel]
  have eq : (columnDenominator (n+2) : PowerSeries ℤ) =
      (columnDenominator (n+2) : PowerSeries ℤ) * (columnSeries (n+2) * G) := by
    have e := determinant (update n) (input n) (-w)
    rw [he, update_det, ← restricted_denominator, mul_assoc] at e
    exact e
  have hq : (columnDenominator (n+2) : PowerSeries ℤ) ≠ 0 := by
    intro e
    have hh := congrArg (PowerSeries.coeff 0) e
    rw [Polynomial.coeff_coe, (column_denominator (by omega)).2.1, map_zero] at hh
    exact one_ne_zero hh
  have hg : columnSeries (n+2) * G = 1 :=
    mul_left_cancel₀ hq (eq.symm.trans (mul_one _).symm)
  have hf : PowerSeries.constantCoeff (columnSeries (n+2)) = ↑(1 : ℤˣ) := by
    simp [columnSeries, empty_count]
  have hi : (columnSeries (n+2)).invOfUnit 1 = G := by
    have hu := PowerSeries.mul_invOfUnit (columnSeries (n+2)) 1 hf
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hg) (hu.trans hg.symm)
  rw [Reciprocal.coeff, hi]
  unfold G
  rw [map_add, PowerSeries.coeff_succ_X_mul, coeff_prod, Matrix.neg_mul]
  simp [w]

private theorem modified_columns (h : IsComplement n Y Z) (i j : ℕ)
    (hij : i+j ≤ gap (n+2)) :
    Z * update n^i * (restricted n^j * input n) =
      Z * restricted n^(i+j) * input n := by
  induction i generalizing j with
  | zero => rw [pow_zero, Matrix.mul_one, Nat.zero_add, Matrix.mul_assoc]
  | succ i ih =>
    have e : Z * restricted n^i * input n = 0 := by
      refine Matrix.ext fun a b => ?_
      cases b
      rw [Matrix.mul_assoc]
      exact congrFun (congrFun h.cols a) ⟨i, by omega⟩
    have hz : Z * update n^i * input n = 0 := by
      simpa using (ih 0 (by omega)).trans (by simpa using e)
    have he : Z * update n^i * update n = Z * update n^i * restricted n := by
      conv_lhs => arg 2; unfold update
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hz, Matrix.zero_mul, sub_zero]
    rw [pow_succ, ← Matrix.mul_assoc Z (update n^i) (update n), he, Matrix.mul_assoc, ← Matrix.mul_assoc (restricted n),
      ← pow_succ', ih _ (by omega), show i+(j+1) = i+1+j by omega]

private theorem projected (h : IsComplement n Y Z) :
    update n^gap (n+2) * input n = Y * (Z * restricted n^gap (n+2) * input n) := by
  have he := modified_columns h (gap (n+2)) 0 le_rfl
  rw [pow_zero, Matrix.one_mul, Nat.add_zero (gap (n+2))] at he
  rw [← he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.2, project, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc, nil, Matrix.mul_zero, sub_zero]

theorem IsComplement.evolve (h : IsComplement n Y Z) (j : ℕ) :
    update n^j * Y = Y * core Y Z ^ j := by
  induction j with
  | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
  | succ j ih =>
    rw [pow_succ, pow_succ, Matrix.mul_assoc, ← Matrix.mul_assoc Y, ← ih, Matrix.mul_assoc,
      ← updated_core h, ← Matrix.mul_assoc Y Z, h.2, project, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc (sectionCols n), invariant h, Matrix.mul_zero, sub_zero]

/-- The smaller Hankel matrix is the moment matrix of the very same compression. -/
theorem reciprocal (h : IsComplement n Y Z) (j : ℕ) :
    -Reciprocal.coeff (n+2) (gap (n+2)+1+j) =
      ((output n * restricted n^gap (n+2) * Y) * core Y Z ^ j *
        (Z * restricted n^gap (n+2) * input n)) () () := by
  rw [show gap (n+2)+1+j = j+gap (n+2)+1 by omega, inverse, pow_add,
    Matrix.mul_assoc (update n^j), projected h, ← Matrix.mul_assoc (update n^j), h.evolve]
  simp only [Matrix.mul_assoc]

end Compression
end ConjectureLab.ShiftedArraysTable

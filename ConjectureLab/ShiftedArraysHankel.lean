module

public import ConjectureLab.ShiftedArraysColumnSeries
import Mathlib.Tactic.Ring

/-! # A Hankel criterion and the square determinant in A250351

The rank of any d by d block gives the exact order, even if the
recurrence is only required on a tail. The initial determinant factors
as a unit times a square over the integers. The stable transfer has rank d
and its kernel admits the same coordinate projection in every characteristic.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable
open Finset Matrix Window Orbit ColumnSeries
open scoped Classical

variable {k : ℕ}

def hankel (k : ℕ) : Matrix (Fin (d k)) (Fin (d k)) ℤ :=
  Matrix.of fun i j => (count (i.val+j.val) k : ℤ)

/-- The d by d block starting at any index. -/
def hankelBlock (k s : ℕ) : Matrix (Fin (d k)) (Fin (d k)) ℚ :=
  Matrix.of fun i j => (count (s+i.val+j.val) k : ℚ)

private theorem extend_forward {r : ℕ} (hk : 2 ≤ k) (s : ℕ) (x : Fin r → ℚ)
    (h : ∀ n < d k, ∑ i, (count (s+n+i.val) k : ℚ) * x i = 0) :
    ∀ n, ∑ i, (count (s+n+i.val) k : ℚ) * x i = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n < d k
    · exact h n he
    obtain ⟨m, rfl⟩ : ∃ m, n = m+d k := ⟨n-d k, by omega⟩
    have hf (j : Fin r) :
        ∑ i ∈ range (d k+1), (recurrenceCoeff k i : ℚ) * (count (s+m+j.val+i) k : ℚ) = 0 := by
      simpa [d] using congrArg (Int.cast (R := ℚ)) ((stable_recurrence hk).2.2 (s+m+j.val))
    have hz : ∑ i ∈ range (d k+1), (recurrenceCoeff k i : ℚ) *
        (∑ j, (count (s+m+i+j.val) k : ℚ) * x j) = 0 := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun j _ => ?_
      simp_rw [add_right_comm (s+m) _ j.val, ← mul_assoc, ← sum_mul, hf j, zero_mul]
    have ht : recurrenceCoeff k (d k) = 1 := recurrenceCoeff_monic hk
    rw [sum_range_succ, sum_eq_zero (fun i hi => by
      have := mem_range.mp hi
      rw [Nat.add_assoc s m i, ih _ (by omega), mul_zero]), zero_add, ht, Int.cast_one, one_mul] at hz
    simpa only [Nat.add_assoc] using hz

private theorem block_independent {r : ℕ} (hk : 2 ≤ k) (s : ℕ) (ho : OrderAtLeast k r) :
    r ≤ (hankelBlock k s).rank := by
  let A : Matrix (Fin (d k)) (Fin r) ℚ :=
    Matrix.of fun i j => (count (s+i.val+j.val) k : ℚ)
  have h : LinearIndependent ℚ A.col := by
    rw [← Matrix.mulVec_injective_iff, ← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot,
      Matrix.ker_mulVecLin_eq_bot_iff]
    intro x hx
    have hz (n : ℕ) (hn : n < d k) : ∑ i, (count (s+n+i.val) k : ℚ) * x i = 0 := by
      simpa [A, mulVec, dotProduct] using congrFun hx ⟨n,hn⟩
    apply ho x s
    intro n hn
    simpa only [Nat.add_sub_of_le hn] using extend_forward hk s x hz (n-s)
  have he : A.rank = r := by
    simpa only [Fintype.card_fin] using
      (Matrix.vecMul_surjective_iff_rank_eq_card.mp h.vecMul_surjective)
  have hr : r ≤ d k := he ▸ A.rank_le_height
  exact he.ge.trans (rank_submatrix_le (hankelBlock k s) id (Fin.castLE hr))

private theorem block_spanned {r : ℕ} (hk : 2 ≤ k) (s : ℕ) (hr : r ≤ (hankelBlock k s).rank) :
    OrderAtLeast k r := by
  intro x m hx
  by_contra hne
  have hf (n : ℕ) := congrArg (Int.cast (R := ℚ)) ((stable_recurrence hk).2.2 n)
  have hy := relation_from_start hk (fun n => count n k)
    (fun n => by simpa using hf n) x m hx
  let support := univ.filter fun i => x i ≠ 0
  have hs : support.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨t, ht, hmax⟩ := exists_max_image support Fin.val hs
  have ht' : x t ≠ 0 := (mem_filter.mp ht).2
  let v := fun j (i : Fin (d k)) => (count (s+i.val+j) k : ℚ)
  let W := Submodule.span ℚ (Set.range fun j : Fin t.val => v j.val)
  have hv (j : ℕ) : v j ∈ W := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases hj : j < t.val
      · exact Submodule.subset_span ⟨⟨j,hj⟩, rfl⟩
      have hsum : ∑ i, x i • v (j-t.val+i.val) = 0 := by
        funext u
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, Pi.zero_apply]
        simpa only [Nat.add_assoc, mul_comm] using hy (s+u.val+(j-t.val))
      rw [← sum_erase_add _ _ (mem_univ t), Nat.sub_add_cancel (by omega)] at hsum
      apply (W.smul_mem_iff ht').mp
      rw [eq_neg_of_add_eq_zero_right hsum]
      apply W.neg_mem
      refine W.sum_mem fun i hi => ?_
      by_cases hn : x i = 0
      · rw [hn, zero_smul]
        exact W.zero_mem
      have hle := hmax i (mem_filter.mpr ⟨mem_univ _, hn⟩)
      have hlt : i.val ≠ t.val := fun e => (mem_erase.mp hi).1 (Fin.ext e)
      exact W.smul_mem _ (ih _ (by omega))
  have hle : Submodule.span ℚ (Set.range (hankelBlock k s).col) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hv j.val
  have hw : Module.finrank ℚ W ≤ t.val := by
    simpa only [Fintype.card_fin, Set.finrank, W] using
      (finrank_range_le_card (R := ℚ) (fun j : Fin t.val => v j.val))
  rw [Matrix.rank_eq_finrank_span_cols] at hr
  exact t.isLt.not_ge (hr.trans ((Submodule.finrank_mono hle).trans hw))

/-- The exact least order on every tail is the rank of any consecutive
d by d Hankel block. This remains valid if the determinant vanishes. -/
theorem order_iff_hankel_rank (hk : 2 ≤ k) (s r : ℕ) :
    OrderAtLeast k r ↔ r ≤ (hankelBlock k s).rank :=
  ⟨block_independent hk s, block_spanned hk s⟩

/-- The general order is minimal precisely when this Hankel determinant
is nonzero. -/
theorem order_iff_hankel (hk : 2 ≤ k) :
    OrderAtLeast k (3 * 2^(k-2)) ↔ (hankel k).det ≠ 0 := by
  let H := (Int.castRingHom ℚ).mapMatrix (hankel k)
  have he : H.det = 0 ↔ (hankel k).det = 0 := by
    unfold H
    rw [← RingHom.map_det]
    simp
  have h : hankelBlock k 0 = H := by
    ext i j
    simp [H, hankelBlock, hankel]
  rw [order_iff_hankel_rank hk 0, h, Ne, ← he, ← Ne, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit,
    Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
  exact ⟨fun h => le_antisymm H.rank_le_height h, fun h => h.ge⟩

namespace Hankel

private theorem power_mirror (r : ℕ) (s t : State k) :
    (transfer k ^ r) (mirror t) (mirror s) = (transfer k ^ r) s t := by
  induction r generalizing s t with
  | zero =>
    have h : mirror t = mirror s ↔ s = t :=
      ⟨fun he => by simpa using congrArg mirror he.symm, fun e => by rw [e]⟩
    simp [Matrix.one_apply, h]
  | succ r ih =>
    conv_lhs => rw [pow_succ, Matrix.mul_apply, ← Equiv.sum_comp (dual k)]
    conv_rhs => rw [pow_succ', Matrix.mul_apply]
    simp only [dual, Equiv.coe_fn_mk, ih, transfer_mirror, mul_comm]

/-- The matrix of the pairing after k transfers. -/
def form (k : ℕ) : Matrix (State k) (State k) ℤ :=
  (transfer k ^ k).submatrix id (dual k)

theorem form_symmetric (k : ℕ) : (form k)ᵀ = form k := by
  ext s t
  simpa [form, dual] using power_mirror k s (mirror t)

/-- The first d powers of the transfer applied to the initial state. -/
def Krylov (k : ℕ) : Matrix (Fin (d k)) (State k) ℤ :=
  Matrix.of fun i => (transfer k ^ i.val) (start k)

theorem gram (k : ℕ) :
    hankel k = Krylov k * form k * (Krylov k)ᵀ := by
  ext i j
  change (count (i.val+j.val) k : ℤ) = _
  rw [count_eq_transfer, show i.val+j.val+k = i.val+k+j.val by omega, pow_add,
    Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (dual k)
      (fun t => (transfer k ^ (i.val+k)) (start k) t * (transfer k ^ j.val) t (finish k))]
  refine sum_congr rfl fun t _ => ?_
  have h : (transfer k ^ j.val) (mirror t) (finish k) =
      (transfer k ^ j.val) (start k) t := power_mirror j.val (start k) t
  rw [pow_add, Matrix.mul_apply]
  simp only [dual, Equiv.coe_fn_mk, h, transpose_apply, Matrix.mul_apply, Krylov,
    Matrix.of_apply, form, submatrix_apply, id_eq]

/-- The three allowed prefixes give coordinates on the quotient by the
generalized kernel. -/
def excluded (n : ℕ) (s : State (n+2)) := ∃ w : State n, prepend true (prepend false w) = s

/-- Choose all states except those beginning with a pending position followed
by a filled one. The dual operation reverses and complements these bits. -/
def coordinates (n : ℕ) : Fin (d (n+2)) ≃ {s : State (n+2) // ¬excluded n s} := by
  let f := fun w : State n => prepend true (prepend false w)
  have hi : Function.Injective f := by
    intro w v e
    funext i
    simpa [f, prepend] using congrFun e i.succ.succ
  let e : {s : State (n+2) // excluded n s} ≃ State n := (Equiv.ofInjective f hi).symm
  have hs : Fintype.card {s : State (n+2) // excluded n s} = 2^n :=
    (Fintype.card_congr e).trans (state_count n)
  refine (Fintype.equivFinOfCardEq ?_).symm
  rw [Fintype.card_subtype_compl, hs, state_count, dimension_split (show 2 ≤ n+2 by omega),
    Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  simp [d]

private def index (n : ℕ) (i : Fin (d (n+2))) : State (n+2) := (coordinates n i).val

private theorem restricted_sum {F : Type*} [Field F] {n : ℕ} (u : State (n+2) → F)
    (hu : ∀ w : State n, u (prepend true (prepend false w)) = 0) (v : State (n+2) → F) :
    ∑ i, u (index n i) * v (index n i) = ∑ s, u s * v s := by
  rw [← Fintype.sum_subtype_add_sum_subtype (excluded n) (fun s => u s * v s)]
  have hz : ∑ s : {s // excluded n s}, u s.val * v s.val = 0 := by
    refine sum_eq_zero fun s _ => ?_
    obtain ⟨w, he⟩ := s.property
    rw [← he, hu, zero_mul]
  rw [hz, zero_add]
  exact Equiv.sum_comp (coordinates n) (fun s => u s.val * v s.val)

private def minor (n : ℕ) := (form (n+2)).submatrix (index n) (index n)

private theorem mapped_form (F : Type*) [Field F] (k : ℕ) :
    (form k).map (Int.castRingHom F) =
      (transferOver F k ^ k).submatrix id (dual k) := by
  have e := map_pow (Int.castRingHom F).mapMatrix (transfer k) k
  exact congrArg (fun A : Matrix (State k) (State k) F => A.submatrix id (dual k)) e

private theorem through_minor (F : Type*) [Field F] (n : ℕ) :
    let B := (form (n+2)).map (Int.castRingHom F)
    let G := (minor n).map (Int.castRingHom F)
    ∃ Y : Matrix (State (n+2)) (Fin (d (n+2))) F,
      B.submatrix id (index n) = Y * G ∧ B = Y * G * Yᵀ := by
  intro B G
  have hT : Bᵀ = B := by
    change (form (n+2))ᵀ.map (Int.castRingHom F) = _
    rw [form_symmetric]
  have e : B = (transferOver F (n+2) ^ (n+2)).submatrix id (dual (n+2)) :=
    mapped_form F (n+2)
  choose u hz he using fun s : State (n+2) => Stable.remove_pattern F
    (show (n+2)/2 ≤ n+2 by omega) (Pi.single s 1)
  let Y := Matrix.of fun s i => u s (index n i)
  have h (s t : State (n+2)) : B s t = ∑ i, Y s i * B (index n i) t := by
    rw [e]
    change _ = ∑ i, u s (index n i) * (transferOver F (n+2) ^ (n+2)) (index n i) (dual _ t)
    rw [restricted_sum (u s) (hz s) (fun j => (transferOver F (n+2) ^ (n+2)) j (dual _ t))]
    simpa [vecMul, dotProduct, Pi.single_apply] using (congrFun (he s) (dual _ t)).symm
  have h₁ : B.submatrix id (index n) = Y * G := by
    ext s i
    exact h s (index n i)
  refine ⟨Y, h₁, ?_⟩
  rw [← h₁]
  ext s t
  rw [Matrix.mul_apply]
  have hs (a b : State (n+2)) : B a b = B b a := congrFun (congrFun hT b) a
  rw [hs s t, h t s]
  refine sum_congr rfl fun i _ => ?_
  rw [hs _ s, mul_comm]
  rfl

private theorem minor_unit (n : ℕ) :
    IsUnit (minor n).det := by
  have full (F : Type) [Field F] : ((Int.castRingHom F).mapMatrix (minor n)).det ≠ 0 := by
    have h := stable_rank F (show 2 ≤ n+2 by omega) (r := n+2) (by omega)
    have hr : ((form (n+2)).map (Int.castRingHom F)).rank = d (n+2) := by
      rw [mapped_form]
      exact (rank_submatrix _ (Equiv.refl _) (dual _)).trans h
    obtain ⟨Y, _, hy⟩ := through_minor F n
    rw [hy] at hr
    apply IsUnit.ne_zero
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit,
      Matrix.mulVec_surjective_iff_rank_eq_card]
    apply le_antisymm (Matrix.rank_le_card_width _)
    rw [Fintype.card_fin]
    exact hr.ge.trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))
  suffices h : (minor n).det.natAbs = 1 by rw [Int.isUnit_iff]; omega
  by_contra bad
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd bad
  have : Fact (Nat.Prime p) := ⟨hp⟩
  apply full (ZMod p)
  rw [← RingHom.map_det, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.natAbs_dvd_natAbs.mp (by simpa using hd)

private theorem det_product (n : ℕ) :
    (hankel (n+2)).det * (minor n).det =
      (Krylov (n+2) * (form (n+2)).submatrix id (index n)).det ^ 2 := by
  let f := Int.castRingHom ℚ
  let X := (Krylov (n+2)).map f
  let G := (minor n).map f
  let B := (form (n+2)).map f
  obtain ⟨Y, h₁, h₂⟩ := through_minor ℚ n
  have h₃ : f.mapMatrix (hankel (n+2)) = (X * Y) * G * (X * Y)ᵀ := by
    rw [gram]
    change (Krylov (n+2) * form (n+2) * (Krylov (n+2))ᵀ).map f = _
    rw [Matrix.map_mul, Matrix.map_mul]
    change X * B * Xᵀ = _
    simp only [show B = Y * G * Yᵀ from h₂, transpose_mul, Matrix.mul_assoc]
  have h₄ : f.mapMatrix (Krylov (n+2) * (form (n+2)).submatrix id (index n)) =
      (X * Y) * G := by
    change (Krylov (n+2) * (form (n+2)).submatrix id (index n)).map f = _
    rw [Matrix.map_mul]
    change X * B.submatrix id (index n) = _
    rw [show B.submatrix id (index n) = Y * G from h₁, Matrix.mul_assoc]
  apply (show Function.Injective f from Int.cast_injective)
  rw [map_mul, map_pow, RingHom.map_det, RingHom.map_det, RingHom.map_det, h₃, h₄]
  change ((X * Y) * G * (X * Y)ᵀ).det * G.det = _
  rw [det_mul, det_mul, det_transpose]
  ring

/-- A square orbit matrix at width n+2, beginning after s steps. Its columns
are exactly the coordinates specified in Appendix D, in an arbitrary fixed order. -/
def fixedOrbit (n s : ℕ) : Matrix (Fin (d (n+2))) (Fin (d (n+2))) ℤ :=
  Matrix.of fun i j =>
    (transfer (n+2) ^ (s+i.val)) (start (n+2)) (dual _ (coordinates n j).val)

/-- At the initial shift used by the counting formula, this precise minor
gives the square root of the absolute Hankel determinant. -/
theorem shifted_square (n : ℕ) :
    |(hankel (n+2)).det| = (fixedOrbit n (n+2)).det ^ 2 := by
  have h : fixedOrbit n (n+2) = Krylov (n+2) * (form (n+2)).submatrix id (index n) := by
    ext i j
    rw [fixedOrbit, Matrix.of_apply, Nat.add_comm (n+2) i.val, pow_add]
    rfl
  have e := congrArg abs (det_product n)
  rw [abs_mul, Int.isUnit_iff_abs_eq.mp (minor_unit n), mul_one, ← h] at e
  exact e.trans (abs_of_nonneg (sq_nonneg _))

end Hankel

/-- An exact square up to sign, possibly zero. -/
theorem hankel_square (hk : 2 ≤ k) :
    ∃ a : ℤ, (hankel k).det = a^2 ∨ (hankel k).det = -(a^2) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n+2 := ⟨k-2, by omega⟩
  have he := Hankel.det_product n
  refine ⟨(Hankel.Krylov (n+2) * (Hankel.form (n+2)).submatrix id (Hankel.index n)).det, ?_⟩
  rcases Int.isUnit_iff.mp (Hankel.minor_unit n) with e | e
  · rw [e, mul_one] at he
    exact Or.inl he
  · rw [e, mul_neg_one] at he
    exact Or.inr (neg_eq_iff_eq_neg.mp he)


/-- Rows of the forward orbit after the k initial transfers. -/
def orbitRows (k : ℕ) : Matrix (Fin (d k)) (State k) ℚ :=
  Matrix.of fun i => (transferOver ℚ k ^ (i.val+k)) (start k)

open Hankel in
private theorem orbit_form (k : ℕ) :
    (orbitRows k).submatrix (Equiv.refl _) (dual k) =
      (Krylov k).map (Int.castRingHom ℚ) * (form k).map (Int.castRingHom ℚ) := by
  rw [← Matrix.map_mul]
  ext i s
  change (transferOver ℚ k ^ (i.val+k)) (start k) (dual _ s) = _
  have he : transferOver ℚ k ^ (i.val+k) =
      (Int.castRingHom ℚ).mapMatrix (transfer k ^ (i.val+k)) :=
    (map_pow (Int.castRingHom ℚ).mapMatrix (transfer k) (i.val+k)).symm
  rw [he, pow_add]
  rfl

open Hankel in
/-- Cyclicity on the stable image is necessary and sufficient. -/
theorem order_iff_cyclic (hk : 2 ≤ k) :
    OrderAtLeast k (3 * 2^(k-2)) ↔ (orbitRows k).rank = 3 * 2^(k-2) := by
  rw [order_iff_hankel hk]
  obtain ⟨n, rfl⟩ : ∃ n, k = n+2 := ⟨k-2, by omega⟩
  let f := Int.castRingHom ℚ
  let X := (Krylov (n+2)).map f
  let G := (minor n).map f
  let B := (form (n+2)).map f
  let R := Krylov (n+2) * (form (n+2)).submatrix id (index n)
  have he : (hankel (n+2)).det ≠ 0 ↔ (f.mapMatrix R).det ≠ 0 := by
    rw [← RingHom.map_det]
    have hd : (hankel (n+2)).det * (minor n).det = R.det^2 := det_product n
    have hn := (minor_unit n).ne_zero
    rw [← mul_ne_zero_iff_right hn, hd]
    simp [f]
  obtain ⟨Y, h₁, h₂⟩ := through_minor ℚ n
  have hm : f.mapMatrix R = X * (Y * G) := by
    change (Krylov (n+2) * (form (n+2)).submatrix id (index n)).map f = _
    rw [Matrix.map_mul]
    exact congrArg (X * ·) h₁
  rw [he, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_surjective_iff_isUnit, Matrix.mulVec_surjective_iff_rank_eq_card,
    Fintype.card_fin, ← rank_submatrix (orbitRows (n+2)) (Equiv.refl _) (dual _),
    orbit_form]
  change (f.mapMatrix R).rank = d (n+2) ↔ (X * B).rank = d (n+2)
  have hz : (X * B).submatrix id (index n) = f.mapMatrix R := by
    rw [Matrix.submatrix_mul _ _ id id _ Function.bijective_id, hm]
    exact congrArg (X * ·) h₁
  constructor
  · intro hr
    have hl := Matrix.rank_submatrix_le (X * B) id (index n)
    rw [hz, hr] at hl
    exact le_antisymm (by simpa only [Fintype.card_fin] using (X*B).rank_le_card_height) hl
  · intro hr
    rw [show B = Y * G * Yᵀ from h₂, ← Matrix.mul_assoc, ← hm] at hr
    exact le_antisymm (by simpa only [Fintype.card_fin] using (f.mapMatrix R).rank_le_card_width)
      (hr.ge.trans (rank_mul_le_left _ _))

end ConjectureLab.ShiftedArraysTable

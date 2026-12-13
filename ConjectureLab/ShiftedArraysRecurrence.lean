module

public import ConjectureLab.ShiftedArraysRank
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.Algebra.Field.ZMod

/-! # The integer recurrence of order 3 · 2^(k−2) for A250351

The stable rank gives the exact multiplicity of zero in the characteristic
polynomial over any field. The remaining factor gives a recurrence whose
two end coefficients are units. It applies at every length because the
initial row is already in the stable image.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable
open Matrix Module Polynomial Finset
open scoped Classical

variable {k : ℕ}

theorem dimension_split (hk : 2 ≤ k) :
    2^k = 2^(k-2) + 3 * 2^(k-2) := by
  calc
    2^k = 2^(k-2) * 4 := by rw [← Nat.sub_add_cancel hk, Nat.add_sub_cancel, pow_add]; rfl
    _ = _ := by omega

/-- The exact multiplicity of the eigenvalue zero, also after reduction
modulo any prime. -/
theorem charpoly_trailing (F : Type*) [Field F] (hk : 2 ≤ k) :
    (transferOver F k).charpoly.natTrailingDegree = 2^(k-2) := by
  let A := transferOver F k
  have hd := LinearMap.finrank_range_add_finrank_ker (A ^ (2^k)).toLin'
  have hn : k/2 ≤ 2^k := (Nat.div_le_self _ _).trans Nat.lt_two_pow_self.le
  have he : finrank F (LinearMap.range (A ^ (2^k)).toLin') = 3 * 2^(k-2) :=
    stable_rank F hk hn
  rw [he, Module.finrank_pi, state_count] at hd
  change A.charpoly.natTrailingDegree = _
  rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_zero_eq,
    Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.genEigenspace_nat,
    zero_smul, sub_zero, Module.finrank_pi, state_count, ← Matrix.toLin'_pow]
  exact Nat.add_left_cancel (hd.trans ((dimension_split hk).trans (Nat.add_comm ..)))

/-- Coefficients in forward order. The characteristic polynomial is
divided by its power of X, without dividing any integer coefficients. -/
def recurrenceCoeff (k i : ℕ) : ℤ :=
  (transfer k).charpoly.coeff (2^(k-2) + i)

private theorem trailing_ne (F : Type*) [Field F] (hk : 2 ≤ k) :
    (recurrenceCoeff k 0 : F) ≠ 0 := by
  have h := coeff_natTrailingDegree_ne_zero.mpr (transferOver F k).charpoly_monic.ne_zero
  rw [charpoly_trailing F hk, transferOver, charpoly_map, coeff_map] at h
  simpa [recurrenceCoeff] using h

theorem recurrenceCoeff_unit (hk : 2 ≤ k) :
    recurrenceCoeff k 0 = 1 ∨ recurrenceCoeff k 0 = -1 := by
  suffices (recurrenceCoeff k 0).natAbs = 1 by omega
  by_contra hn
  obtain ⟨p, hp, h⟩ := Nat.exists_prime_and_dvd hn
  have : Fact p.Prime := ⟨hp⟩
  apply trailing_ne (ZMod p) hk
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
  exact Int.natAbs_dvd_natAbs.mp (by simpa using h)

theorem recurrenceCoeff_monic (hk : 2 ≤ k) :
    recurrenceCoeff k (3 * 2^(k-2)) = 1 := by
  rw [recurrenceCoeff, ← dimension_split hk]
  have h := (transfer k).charpoly_monic.coeff_natDegree
  rwa [Matrix.charpoly_natDegree_eq_dim, state_count] at h

theorem low_coeff_zero (hk : 2 ≤ k) {i : ℕ} (hi : i < 2^(k-2)) :
    (transfer k).charpoly.coeff i = 0 := by
  rw [← charpoly_trailing ℚ hk] at hi
  have h := coeff_eq_zero_of_lt_natTrailingDegree hi
  rw [transferOver, charpoly_map, coeff_map] at h
  simpa using h

/-- Once the image stabilizes, a matrix killing any later power already
kills the stable image. -/
private theorem kill_image (hk : 2 ≤ k) {r : ℕ} (hr : k/2 ≤ r) (m : ℕ)
    (B : Matrix (State k) (State k) ℚ) (h : B * transferOver ℚ k ^ m = 0) :
    B * transferOver ℚ k ^ r = 0 := by
  let A := transferOver ℚ k
  have hs : LinearMap.range (A ^ (r+m)).toLin' ≤ LinearMap.range (A ^ r).toLin' := by
    rintro _ ⟨x, rfl⟩
    refine ⟨A ^ m *ᵥ x, ?_⟩
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, mulVec_mulVec, pow_add]
  have he := Submodule.eq_of_le_of_finrank_eq hs
    ((stable_rank ℚ hk (r := r+m) (by omega)).trans
      (stable_rank ℚ hk (r := r) (by omega)).symm)
  apply Matrix.mulVec_injective
  funext v
  have hv : (A ^ r) *ᵥ v ∈ LinearMap.range (A ^ (r+m)).toLin' := by
    rw [he]
    exact ⟨v, rfl⟩
  obtain ⟨y, hy⟩ := hv
  change B * A ^ m = 0 at h
  change (B * A ^ r) *ᵥ v = (0 : Matrix _ _ ℚ) *ᵥ v
  rw [Matrix.toLin'_apply] at hy
  rw [← mulVec_mulVec, ← hy, mulVec_mulVec, Nat.add_comm r m, pow_add,
    ← Matrix.mul_assoc, h, Matrix.zero_mul, zero_mulVec, zero_mulVec]

private theorem kill_integer (hk : 2 ≤ k) {r : ℕ} (hr : k/2 ≤ r) (m : ℕ)
    (B : Matrix (State k) (State k) ℤ) (h : B * transfer k ^ m = 0) :
    B * transfer k ^ r = 0 := by
  let c : Matrix (State k) (State k) ℤ →+* Matrix (State k) (State k) ℚ :=
    (Int.castRingHom ℚ).mapMatrix
  have e : c B * transferOver ℚ k ^ m = 0 := by
    change c B * c (transfer k) ^ m = 0
    rw [← map_pow, ← map_mul, h, map_zero]
  have he : c B * c (transfer k) ^ r = 0 := kill_image hk hr m _ e
  rw [← map_pow, ← map_mul] at he
  ext i j
  simpa [c] using congrFun (congrFun he i) j

/-- The characteristic polynomial without its zero roots kills every
power of the transfer from the stabilization index onward. -/
theorem stable_matrix (hk : 2 ≤ k) {r : ℕ} (hr : k/2 ≤ r) :
    ∑ i ∈ range (3 * 2^(k-2) + 1),
      recurrenceCoeff k i • transfer k ^ (i+r) = 0 := by
  let m := 2^(k-2)
  let d := 3*m
  let B := ∑ i ∈ range (d+1), recurrenceCoeff k i • transfer k ^ i
  have h := (transfer k).aeval_self_charpoly
  rw [aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, state_count, dimension_split hk,
    Nat.add_assoc, sum_range_add] at h
  rw [sum_eq_zero (fun i hi => by rw [low_coeff_zero hk (mem_range.mp hi), zero_smul]),
    zero_add] at h
  have hb : B * transfer k ^ m = 0 := by
    rw [← h]
    unfold B
    rw [Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, ← pow_add, Nat.add_comm i m]
    rfl
  have hz := kill_integer hk hr m _ hb
  unfold B at hz
  rw [Finset.sum_mul] at hz
  simpa only [d, m, smul_mul_assoc, ← pow_add] using hz

/-- The same vector certificate as in the finite column proofs, now
obtained from the stable rank for an arbitrary width. -/
theorem stable_certificate (hk : 2 ≤ k) :
    ∑ i ∈ range (3 * 2^(k-2) + 1),
      recurrenceCoeff k i • (transfer k ^ (i+k)).row (start k) = 0 := by
  have hz := stable_matrix hk (r := k) (by omega)
  funext j
  simpa only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.zero_apply, Pi.zero_apply]
    using congrFun (congrFun hz (start k)) j

/-- The sharp rank bound gives an integer recurrence from the first index.
Its end coefficients are units. No minimality assumption is made. -/
theorem stable_recurrence (hk : 2 ≤ k) :
    recurrenceCoeff k (3 * 2^(k-2)) = 1 ∧ IsUnit (recurrenceCoeff k 0) ∧
    ∀ n, ∑ i ∈ range (3 * 2^(k-2) + 1),
      recurrenceCoeff k i * (count (n+i) k : ℤ) = 0 :=
  ⟨recurrenceCoeff_monic hk, Int.isUnit_iff.mpr (recurrenceCoeff_unit hk),
    recurrence_of_certificate _ (stable_certificate hk)⟩

/-! ## Lower bounds from a finite list of shifts -/

/-- No rational dependence among the first d shifts, even on a tail.
This excludes every eventual homogeneous recurrence of order less than d. -/
def OrderAtLeast (k d : ℕ) : Prop :=
  ∀ (x : Fin d → ℚ) (m : ℕ),
    (∀ n ≥ m, ∑ i, (count (n+i.val) k : ℚ) * x i = 0) → x = 0

/-- A linear combination of successive terms, with the first coefficient
multiplying the unshifted sequence. -/
def shifted (a : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c::cs, n => c * a n + shifted a cs (n+1)

/-- A recurrence with nonzero constant term propagates every rational
dependence on a tail back to the beginning of the sequence. -/
theorem relation_from_start {d : ℕ} (hk : 2 ≤ k) (f : ℕ → ℚ)
    (hf : ∀ n, ∑ i ∈ range (3 * 2^(k-2) + 1),
      (recurrenceCoeff k i : ℚ) * f (n+i) = 0) (x : Fin d → ℚ) (m : ℕ)
    (h : ∀ n ≥ m, ∑ i, f (n+i.val) * x i = 0) :
    ∀ n, ∑ i, f (n+i.val) * x i = 0 := by
  induction m with
  | zero => exact fun n => h n (Nat.zero_le _)
  | succ m ih =>
    apply ih
    intro n hn
    by_cases hl : m+1 ≤ n
    · exact h n hl
    have he : ∑ i ∈ range (3 * 2^(k-2) + 1), (recurrenceCoeff k i : ℚ) *
        (∑ j, f (n+i+j.val) * x j) = 0 := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun j _ => ?_
      simp_rw [add_right_comm n _ j.val, ← mul_assoc, ← sum_mul, hf, zero_mul]
    have hnz : (recurrenceCoeff k 0 : ℚ) ≠ 0 := trailing_ne ℚ hk
    rw [sum_range_succ', sum_eq_zero (fun i _ => by rw [h _ (by omega), mul_zero]),
      zero_add, Nat.add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left hnz

private theorem shifted_relation {d : ℕ} (a : ℕ → ℕ) (cs : List ℕ) (x : Fin d → ℚ)
    (h : ∀ n, ∑ i, (a (n+i.val) : ℚ) * x i = 0) (n : ℕ) :
    ∑ i, (shifted a cs (n+i.val) : ℚ) * x i = 0 := by
  induction cs generalizing n with
  | nil => simp [shifted]
  | cons c cs ih =>
    simp only [shifted, Nat.cast_add, Nat.cast_mul, add_mul, sum_add_distrib, mul_assoc,
      ← mul_sum, h, mul_zero, zero_add]
    simpa only [add_right_comm n 1] using ih (n+1)

/-- A nonzero term after d−1 zeros makes the reversed Hankel matrix upper
triangular modulo p. A rational relation would force its determinant to vanish. -/
theorem order_of_witness {d p : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (cs : List ℕ)
    (hz : ∀ i < d-1, shifted (fun n => count n k) cs i % p = 0)
    (hn : shifted (fun n => count n k) cs (d-1) % p ≠ 0) :
    OrderAtLeast k d := by
  let a := fun n => count n k
  let b := shifted a cs
  let H : Matrix (Fin d) (Fin d) ℤ := of fun i j => b (i.rev.val+j.val)
  let A := (Int.castRingHom (ZMod p)).mapMatrix H
  have he (i j) : A i j = 0 ↔ b (i.rev.val+j.val) % p = 0 := by
    simp [A, H, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  have ht : A.IsUpperTriangular := by
    intro i j hij
    rw [he, Fin.val_rev]
    apply hz
    change j < i at hij
    omega
  have ha : A.det ≠ 0 := by
    rw [det_of_isUpperTriangular ht]
    apply prod_ne_zero_iff.mpr
    intro i _
    rw [Ne, he, Fin.val_rev, show d - (i.val+1) + i.val = d-1 by omega]
    exact hn
  intro x m hx
  by_contra hne
  have hf (n : ℕ) := congrArg (Int.cast (R := ℚ)) ((stable_recurrence hk).2.2 n)
  have hy := shifted_relation a cs x
    (relation_from_start hk (fun n => count n k) (fun n => by simpa using hf n) x m hx)
  have hs : ((Int.castRingHom ℚ).mapMatrix H).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨x, hne, ?_⟩
    funext i
    simpa [mulVec, dotProduct, H, b] using hy i.rev.val
  rw [← RingHom.map_det] at hs
  have hd : H.det = 0 := by simpa using hs
  apply ha
  rw [← RingHom.map_det, hd, map_zero]

end ConjectureLab.ShiftedArraysTable

module

public import ConjectureLab.ShiftedArraysHankel

/-! # Complete finite-field certificates for A250351

At the true order the leading Hankel minor is nonzero. It detects
exactly the primes where the order drops. An explicit height bound
gives a finite test even if numerator and denominator have a common factor.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable
open Finset Matrix ColumnSeries
open scoped Classical

namespace Modular

variable {k r t p : ℕ}

/-- Integer Hankel block at a candidate order, starting with the empty array. -/
def block (k t : ℕ) : Matrix (Fin t) (Fin t) ℤ :=
  Matrix.of fun i j => (count (i.val + j.val) k : ℤ)

/-- Height bound for the determinant of the leading block. -/
def height (k t : ℕ) : ℕ := t.factorial * (k+1)^(t*(t-1))

private theorem count_le (n k : ℕ) : count n k ≤ (k+1)^n := by
  simpa [count, Word] using Fintype.card_subtype_le (@valid n k)

private theorem weight (σ : Equiv.Perm (Fin t)) :
    ∑ i : Fin t, ((σ i).val + i.val) = t*(t-1) := by
  rw [sum_add_distrib, Equiv.sum_comp σ Fin.val, ← Nat.mul_two,
    Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id_mul_two]

theorem det_bound (k t : ℕ) : (block k t).det.natAbs ≤ height k t := by
  rw [det_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin t), (k+1)^(t*(t-1)) := by
      apply sum_le_sum
      intro σ _
      change ((Equiv.Perm.sign σ : ℤ) * ∏ i, (count ((σ i).val+i.val) k : ℤ)).natAbs ≤ _
      rw [Int.natAbs_mul, Int.units_natAbs, one_mul, ← Nat.cast_prod, Int.natAbs_natCast,
        ← weight σ, ← prod_pow_eq_pow_sum]
      exact prod_le_prod fun _ _ => count_le _ _
    _ = height k t := by simp [Fintype.card_perm, height]

private theorem height_mono (h : r ≤ t) : height k r ≤ height k t := by
  exact Nat.mul_le_mul (Nat.factorial_le h) (Nat.pow_le_pow_right (by omega)
    (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)))

/-- Independence of the first t shifts after changing the scalar field. -/
def Independent (F : Type*) [CommRing F] (k t : ℕ) : Prop :=
  ∀ x : Fin t → F, (∀ n : ℕ, ∑ i, (count (n+i.val) k : F) * x i = 0) → x = 0

variable {F : Type*} [Field F]

private theorem successor (hi : Independent F k t) (hn : ¬ Independent F k (t+1)) :
    ∃ c : Fin (t+1) → F, c (Fin.last t) ≠ 0 ∧
      ∀ n : ℕ, ∑ i, (count (n+i.val) k : F) * c i = 0 := by
  unfold Independent at hn
  push Not at hn
  obtain ⟨c, hc, hne⟩ := hn
  refine ⟨c, ?_, hc⟩
  intro hz
  have h := hi (fun i => c i.castSucc) fun n => by
    simpa [Fin.sum_univ_castSucc, hz] using hc n
  apply hne
  funext i
  exact Fin.lastCases hz (fun j => congrFun h j) i

private theorem full (hi : Independent F k t) (hn : ¬ Independent F k (t+1)) :
    ((block k t).det : F) ≠ 0 := by
  obtain ⟨c, hlast, hc⟩ := successor hi hn
  intro hz
  have hdet : ((Int.castRingHom F).mapMatrix (block k t)).det = 0 := by
    rw [← RingHom.map_det]
    exact hz
  obtain ⟨x, hx, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hx
  apply hi x
  let y := fun n => ∑ i, (count (n+i.val) k : F) * x i
  intro n
  change y n = 0
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hs : n < t
    · simpa [block, mulVec, dotProduct, y] using congrFun hzero ⟨n, hs⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m+t := ⟨n-t, by omega⟩
    have hc' : ∑ j, y (m+j.val) * c j = 0 := by
      simp only [y, sum_mul]
      rw [sum_comm]
      refine sum_eq_zero fun i _ => ?_
      simp_rw [add_right_comm m _ i.val, mul_right_comm _ (x i), ← sum_mul, hc, zero_mul]
    rw [Fin.sum_univ_castSucc, sum_eq_zero (fun i _ => by
      rw [ih _ (by simp), zero_mul]), zero_add, Fin.val_last] at hc'
    exact (mul_eq_zero.mp hc').resolve_right hlast

private theorem independent_of_det (h : ((block k t).det : F) ≠ 0) :
    Independent F k t := by
  intro x hx
  by_contra hn
  apply h
  change (Int.castRingHom F) (block k t).det = 0
  rw [RingHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨x, hn, ?_⟩
  funext i
  simpa [block, mulVec, dotProduct] using hx i.val

private theorem down (hi : Independent F k t) (hr : r ≤ t) : Independent F k r := by
  induction t, hr using Nat.le_induction with
  | base => exact hi
  | succ t _ ih =>
    apply ih
    intro x hx
    have hz := hi (Fin.snoc x 0) fun n => by
      rw [Fin.sum_univ_castSucc]
      simpa using hx n
    funext i
    simpa using congrFun hz i.castSucc

private theorem bounded (hk : 2 ≤ k) : ¬ Independent F k (d k+1) := by
  intro hi
  let c : Fin (d k+1) → F := fun i => (recurrenceCoeff k i.val : F)
  have hz := hi c fun n => by
    rw [Fin.sum_univ_eq_sum_range (fun i => (count (n+i) k : F) * (recurrenceCoeff k i : F))]
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_zero, mul_comm] using
      congrArg (Int.cast (R := F)) ((stable_recurrence hk).2.2 n)
  have ht : recurrenceCoeff k (d k) = 1 := recurrenceCoeff_monic hk
  simpa [c, ht] using congrFun hz (Fin.last (d k))

/-- The greatest nonsingular leading block gives the order over any field. -/
theorem independent_iff (hk : 2 ≤ k) :
    Independent F k r ↔ ∃ t, r ≤ t ∧ t ≤ d k ∧ ((block k t).det : F) ≠ 0 := by
  refine ⟨fun h => ?_, fun ⟨_, ht, _, hn⟩ => down (independent_of_det hn) ht⟩
  let S := (range (d k+1)).filter (Independent F k)
  have hr : r ∈ S := mem_filter.mpr ⟨mem_range.mpr (by
    by_contra! ht
    exact bounded hk (down h ht)), h⟩
  obtain ⟨t, ht, hm⟩ := exists_max_image S id ⟨r,hr⟩
  obtain ⟨ht', hi⟩ := mem_filter.mp ht
  have ht'' := mem_range.mp ht'
  refine ⟨t, hm r hr, by omega, full hi ?_⟩
  intro he
  by_cases hd : t = d k
  · subst t
    exact bounded hk he
  exact Nat.not_succ_le_self _ (hm (t+1) (mem_filter.mpr ⟨mem_range.mpr (by omega), he⟩))

theorem rational (hk : 2 ≤ k) : Independent ℚ k r ↔ OrderAtLeast k r := by
  refine ⟨fun h x m hx => ?_, fun h x hx => h x 0 fun n _ => hx n⟩
  apply h
  apply relation_from_start hk (fun n => count n k) _ x m hx
  intro n
  simpa using congrArg (Int.cast (R := ℚ)) ((stable_recurrence hk).2.2 n)

/-- Reduction to any field cannot raise the order. -/
theorem lift_order (hk : 2 ≤ k) (h : Independent F k r) : OrderAtLeast k r := by
  obtain ⟨t, hr, ht, hn⟩ := (independent_iff hk).mp h
  have hz : (block k t).det ≠ 0 := fun e => hn (by rw [e, Int.cast_zero])
  rw [← rational hk, independent_iff hk]
  exact ⟨t, hr, ht, by exact_mod_cast hz⟩

/-- At the true rational order, a single determinant detects every exceptional prime. -/
theorem prime_test (hk : 2 ≤ k) (p : ℕ) [Fact p.Prime] :
    let L := (hankelBlock k 0).rank
    Independent (ZMod p) k L ↔ ¬ p ∣ (block k L).det.natAbs := by
  intro L
  have hn : ¬ OrderAtLeast k (L+1) := by
    rw [order_iff_hankel_rank hk 0]
    exact Nat.not_succ_le_self L
  rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨fun h => full h (fun h' => hn (lift_order hk h')), independent_of_det⟩

/-- A finite set of distinct primes recovers the rational order by taking
the largest modular order, even when there is cancellation over the rationals. -/
theorem primes (hk : 2 ≤ k) (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime)
    (hb : height k (d k) < ∏ p ∈ S, p) :
    OrderAtLeast k r ↔ ∃ p ∈ S, Independent (ZMod p) k r := by
  constructor
  case mpr =>
    rintro ⟨p, hp, hi⟩
    have : Fact p.Prime := ⟨hs p hp⟩
    exact lift_order hk hi
  intro h
  obtain ⟨t, hr, ht, hn⟩ := (independent_iff hk).mp ((rational hk).mpr h)
  have he : (block k t).det ≠ 0 := by exact_mod_cast hn
  have hd : ¬(∏ p ∈ S, p) ∣ (block k t).det.natAbs := by
    intro hu
    exact hb.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.mpr he) hu).trans
      ((det_bound k t).trans (height_mono ht)))
  obtain ⟨p, hp, hnd⟩ : ∃ p ∈ S, ¬p ∣ (block k t).det.natAbs := by
    by_contra! h
    exact hd (prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (hs p hp)) h)
  have : Fact p.Prime := ⟨hs p hp⟩
  refine ⟨p, hp, (independent_iff hk).mpr ⟨t, hr, ht, ?_⟩⟩
  rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]

/-- The square identity halves the bit threshold for testing the full order. -/
theorem full_order (hk : 2 ≤ k) (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime)
    (hb : height k (d k) < (∏ p ∈ S, p)^2) :
    OrderAtLeast k (d k) ↔ ∃ p ∈ S, Independent (ZMod p) k (d k) := by
  constructor
  · intro h
    have he : (hankel k).det ≠ 0 := (order_iff_hankel hk).mp h
    obtain ⟨a, ha⟩ := hankel_square hk
    have heq : (hankel k).det.natAbs = a.natAbs^2 := by
      rcases ha with h' | h' <;> simp [h', Int.natAbs_pow]
    have hpos := Int.natAbs_pos.mpr he
    rw [heq] at hpos
    have h0 : 0 < a.natAbs := Nat.pos_of_ne_zero (by intro e; simp [e] at hpos)
    obtain ⟨p, hp, hnd⟩ : ∃ p ∈ S, ¬p ∣ a.natAbs := by
      by_contra! h'
      have hle := Nat.le_of_dvd h0
        (prod_primes_dvd _ (fun p hp => Nat.prime_iff.mp (hs p hp)) h')
      apply hb.not_ge
      apply (Nat.pow_le_pow_left hle 2).trans
      rw [← heq]
      exact det_bound k (d k)
    have : Fact p.Prime := ⟨hs p hp⟩
    refine ⟨p, hp, independent_of_det ?_⟩
    change ((hankel k).det : ZMod p) ≠ 0
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd, heq]
    exact fun h' => hnd ((hs p hp).dvd_of_dvd_pow h')
  · rintro ⟨p, hp, hi⟩
    have : Fact p.Prime := ⟨hs p hp⟩
    exact lift_order hk hi

/-- A certificate with at most d residues uses only the first 2d−1 counts
when the proposed lower bound is at most d. -/
def Witness (k p r : ℕ) : Prop :=
  ∃ cs : List ℕ, cs.length ≤ d k ∧ (∀ c ∈ cs, c < p) ∧
    (∀ n < r-1, shifted (fun j => count j k) cs n % p = 0) ∧
    shifted (fun j => count j k) cs (r-1) % p ≠ 0

private theorem dot [Fact p.Prime] (x : Fin t → ZMod p) (n : ℕ) :
    (shifted (fun j => count j k) (List.ofFn fun i => (x i).val) n : ZMod p) =
      ∑ i, (count (n+i.val) k : ZMod p) * x i := by
  induction t generalizing n with
  | zero => simp [shifted]
  | succ t ih =>
    rw [List.ofFn_succ, shifted, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
      Fin.sum_univ_succ, ih (fun i => x i.succ)]
    simp [add_right_comm n 1, ← Nat.add_assoc, mul_comm]

theorem exists_witness [Fact p.Prime] (hk : 2 ≤ k) (hr : 0 < r)
    (hi : Independent (ZMod p) k r) : Witness k p r := by
  obtain ⟨t, ht, htd, hn⟩ := (independent_iff hk).mp hi
  let A := (Int.castRingHom (ZMod p)).mapMatrix (block k t)
  have ha : A.det ≠ 0 := by
    unfold A
    rw [← RingHom.map_det]
    exact hn
  have hu := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr ha))
  obtain ⟨x, hx⟩ := hu (fun i => if i.val = r-1 then 1 else 0)
  let cs := List.ofFn fun i => (x i).val
  have he (n : ℕ) (h : n < t) :
      shifted (fun j => count j k) cs n % p = 0 ↔ n ≠ r-1 := by
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
    unfold cs
    rw [dot]
    have e : (A *ᵥ x) ⟨n,h⟩ = if n = r-1 then 1 else 0 := congrFun hx ⟨n,h⟩
    simp only [A, mulVec, dotProduct, block, RingHom.mapMatrix_apply,
      Matrix.map_apply, of_apply, Int.coe_castRingHom, Int.cast_natCast] at e
    rw [e]
    simp
  refine ⟨cs, by simpa [cs] using htd, ?_, fun n h => (he n (by omega)).mpr (by omega), ?_⟩
  · intro a h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    exact (x i).val_lt
  · exact fun h => (he _ (by omega)).mp h rfl

private theorem of_witness [Fact p.Prime] (hk : 2 ≤ k) (hw : Witness k p r) :
    OrderAtLeast k r := by
  obtain ⟨cs, _, _, hz, hn⟩ := hw
  exact order_of_witness hk cs hz hn

/-- Completeness of bounded certificates for arbitrary lower bounds. -/
theorem order_iff_witness (hk : 2 ≤ k) (hr : 0 < r) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime) (hb : height k (d k) < ∏ p ∈ S, p) :
    OrderAtLeast k r ↔ ∃ p ∈ S, Witness k p r := by
  constructor
  · intro h
    obtain ⟨p, hp, hi⟩ := (primes hk S hs hb).mp h
    have : Fact p.Prime := ⟨hs p hp⟩
    exact ⟨p, hp, exists_witness hk hr hi⟩
  · rintro ⟨p, hp, hw⟩
    have : Fact p.Prime := ⟨hs p hp⟩
    exact of_witness hk hw

/-- For minimality of the determinant recurrence the square bound suffices. -/
theorem minimal_iff_witness (hk : 2 ≤ k) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime) (hb : height k (d k) < (∏ p ∈ S, p)^2) :
    OrderAtLeast k (d k) ↔ ∃ p ∈ S, Witness k p (d k) := by
  constructor
  · intro h
    obtain ⟨p, hp, hi⟩ := (full_order hk S hs hb).mp h
    have : Fact p.Prime := ⟨hs p hp⟩
    exact ⟨p, hp, exists_witness hk (by unfold d; positivity) hi⟩
  · rintro ⟨p, hp, hw⟩
    have : Fact p.Prime := ⟨hs p hp⟩
    exact of_witness hk hw

end Modular
end ConjectureLab.ShiftedArraysTable

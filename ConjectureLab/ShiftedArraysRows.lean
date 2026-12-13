module

public import ConjectureLab.ShiftedArrays
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Quotient

/-! # OEIS A250351: a finite sum for every entry and the row polynomials

An array is a word of offsets. A forbidden triple is a set of three increasing
positions at which the shifted entries coincide. Inclusion-exclusion gives
a sum over sets of triples. Each equivalence class they force contributes
one interval intersection, whose length is affine in the width once k ≥ n - 2.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable
open Finset Polynomial
open scoped Classical

abbrev Word (n k : ℕ) := Fin n → Fin (k + 1)
abbrev Triple (n : ℕ) := {t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

variable {n k : ℕ}

def entry (w : Word n k) (i : Fin n) : ℕ := i.val + (w i).val

def equalAt (f : Fin n → ℕ) (t : Triple n) : Prop :=
  f t.val.1 = f t.val.2.1 ∧ f t.val.2.1 = f t.val.2.2

/-- No value occurs at three distinct positions. -/
def valid (w : Word n k) : Prop := ∀ t, ¬ equalAt (entry w) t

/-- The literal count, with positions and entries translated down by one. -/
def count (n k : ℕ) := Fintype.card {w : Word n k // valid w}

/-- The increasing-triple condition is exactly the stated multiplicity bound. -/
theorem valid_iff (w : Word n k) :
    valid w ↔ ∀ v : ℕ, (univ.filter fun i => entry w i = v).card ≤ 2 := by
  constructor
  · intro h v
    let a := univ.filter fun i => entry w i = v
    change a.card ≤ 2
    by_cases ha : a.Nonempty
    · apply le_trans _ (card_le_two (a := a.min' ha) (b := a.max' ha))
      apply card_le_card
      intro i hi
      by_contra hne
      simp only [mem_insert, mem_singleton, not_or] at hne
      have hli := lt_of_le_of_ne (min'_le a i hi) (Ne.symm hne.1)
      have hir := lt_of_le_of_ne (le_max' a i hi) hne.2
      have he (j : Fin n) (hj : j ∈ a) : entry w j = v := (mem_filter.mp hj).2
      exact h ⟨(a.min' ha, i, a.max' ha), hli, hir⟩
        ⟨(he _ (min'_mem _ ha)).trans (he i hi).symm,
          (he i hi).trans (he _ (max'_mem _ ha)).symm⟩
    · simp [not_nonempty_iff_eq_empty.mp ha]
  · rintro h ⟨⟨i, j, l⟩, hij, hjl⟩ ⟨e, f⟩
    change i < j at hij
    change j < l at hjl
    change entry _ i = entry _ j at e
    change entry _ j = entry _ l at f
    apply (not_lt.mpr (h (entry w j)))
    exact two_lt_card_iff.mpr ⟨i, j, l, mem_filter.mpr ⟨mem_univ _, e⟩,
      mem_filter.mpr ⟨mem_univ _, rfl⟩, mem_filter.mpr ⟨mem_univ _, f.symm⟩,
      hij.ne, (hij.trans hjl).ne, hjl.ne⟩

/-- The special column counts exactly the offset words of A250346. -/
theorem column_three (n : ℕ) : count n 3 = ShiftedArrays.count n := by
  rw [count, Fintype.card_subtype, card_filter, ShiftedArrays.count]
  refine sum_congr rfl fun w _ => ?_
  have he (v : ℕ) : ShiftedArrays.occurrences w v =
      (univ.filter fun i => entry w i = v).card := by
    rw [card_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i.val + (w i).val = v <;> simp [ShiftedArrays.hit, entry, h]
  simp_rw [he, valid_iff]

def forced (s : Finset (Triple n)) (f : Fin n → ℕ) : Prop := ∀ t ∈ s, equalAt f t

/-- Identify positions equal in every labeling satisfying the selected triples. -/
def relation (s : Finset (Triple n)) : Setoid (Fin n) :=
  Setoid.ker fun i (f : {f : Fin n → ℕ // forced s f}) => f.val i

abbrev Block (s : Finset (Triple n)) := Quotient (relation s)
abbrev block (s : Finset (Triple n)) := Quotient.mk (relation s)

variable {s : Finset (Triple n)}

private theorem same {f : Fin n → ℕ} (hf : forced s f) {i j : Fin n}
    (h : block s i = block s j) : f i = f j :=
  congrFun (Quotient.exact h : (fun a : {g // forced s g} => a.val i) =
    fun a => a.val j) ⟨f, hf⟩

private theorem joined (t : Triple n) (ht : t ∈ s) :
    block s t.val.1 = block s t.val.2.1 ∧ block s t.val.2.1 = block s t.val.2.2 := by
  constructor
  · exact Quotient.sound (funext fun a => (a.property t ht).1)
  · exact Quotient.sound (funext fun a => (a.property t ht).2)

def positions (B : Block s) := univ.filter fun i => block s i = B

theorem positions_nonempty (B : Block s) : (positions B).Nonempty :=
  ⟨B.out, mem_filter.mpr ⟨mem_univ _, B.out_eq⟩⟩

def left (B : Block s) : Fin n := (positions B).min' (positions_nonempty B)
def right (B : Block s) : Fin n := (positions B).max' (positions_nonempty B)

theorem extremes (B : Block s) : block s (left B) = B ∧ block s (right B) = B :=
  ⟨(mem_filter.mp (min'_mem (positions B) _)).2, (mem_filter.mp (max'_mem (positions B) _)).2⟩

theorem bounds (i : Fin n) :
    (left (block s i)).val ≤ i.val ∧ i.val ≤ (right (block s i)).val := by
  have h : i ∈ positions (block s i) := mem_filter.mpr ⟨mem_univ _, rfl⟩
  exact ⟨min'_le _ i h, le_max' _ i h⟩

/-- Intersection of the integer intervals, truncated at zero by natural subtraction. -/
def width (k : ℕ) (B : Block s) := (left B).val + k + 1 - (right B).val

private def pick (w : {w : Word n k // forced s (entry w)}) (B : Block s) :
    Fin (width k B) :=
  ⟨(w.val (right B)).val, by
    have e := same w.property ((extremes B).1.trans (extremes B).2.symm)
    unfold entry at e
    unfold width
    have := (w.val (left B)).isLt
    omega⟩

private def fill (v : (B : Block s) → Fin (width k B)) (i : Fin n) : Fin (k+1) :=
  ⟨(right (block s i)).val + (v (block s i)).val - i.val, by
    have h := (v (block s i)).isLt
    unfold width at h
    have := bounds (s := s) i
    omega⟩

private theorem entry_fill (v : (B : Block s) → Fin (width k B)) (i : Fin n) :
    entry (fill v) i = (right (block s i)).val + (v (block s i)).val := by
  simp only [entry, fill]
  have := bounds (s := s) i
  omega

private theorem fill_forced (v : (B : Block s) → Fin (width k B)) :
    forced s (entry (fill v)) := by
  intro t ht
  obtain ⟨h, g⟩ := joined t ht
  simp only [equalAt, entry_fill]
  let value (B : Block s) := (right B).val + (v B).val
  exact ⟨congrArg value h, congrArg value g⟩

/-- A forced array has one independent choice for each block. -/
private def choices (s : Finset (Triple n)) (k : ℕ) :
    {w : Word n k // forced s (entry w)} ≃ ((B : Block s) → Fin (width k B)) where
  toFun := pick
  invFun v := ⟨fill v, fill_forced v⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    have e := same w.property (extremes (block s i)).2
    unfold entry at e
    simp only [fill, pick]
    omega
  right_inv v := by
    funext B
    apply Fin.ext
    have h := entry_fill v (right B)
    rw [(extremes B).2] at h
    exact Nat.add_left_cancel h

theorem count_forced (s : Finset (Triple n)) (k : ℕ) :
    Fintype.card {w : Word n k // forced s (entry w)} = ∏ B : Block s, width k B := by
  rw [Fintype.card_congr (choices s k), Fintype.card_pi]
  simp

private def mark (w : Word n k) (t : Triple n) : ℤ :=
  if equalAt (entry w) t then -1 else 0

private theorem indicator (w : Word n k) :
    (if valid w then (1 : ℤ) else 0) =
      ∑ s ∈ (univ : Finset (Triple n)).powerset, ∏ t ∈ s, mark w t := by
  rw [← prod_add_one]
  by_cases h : valid w
  · simp [h, mark, show ∀ t, ¬ equalAt (entry w) t from h]
  · rw [ite_eq_right h, eq_comm]
    unfold valid at h
    obtain ⟨t, ht⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ t) (by simp [mark, not_not.mp ht])

private theorem marked_sum (s : Finset (Triple n)) (k : ℕ) :
    (∑ w : Word n k, ∏ t ∈ s, mark w t) =
      (-1 : ℤ) ^ s.card * ∏ B : Block s, (width k B : ℤ) := by
  rw [← Nat.cast_prod, ← count_forced, Fintype.card_subtype, ← sum_boole, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  unfold mark
  rw [prod_ite_zero, prod_const]
  simp [forced]

/-- Inclusion-exclusion with the exact intersection lengths, valid at every width. -/
theorem inclusion_exclusion (n k : ℕ) :
    (count n k : ℤ) = ∑ s ∈ (univ : Finset (Triple n)).powerset,
      (-1 : ℤ) ^ s.card * ∏ B : Block s, (width k B : ℤ) := by
  rw [count, Fintype.card_subtype, ← sum_boole]
  simp_rw [indicator]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => marked_sum s k

/-- Inclusion-exclusion with an extra condition, for example prescribed
values of two entries. The condition is unchanged in each summand. -/
theorem inclusion_exclusion_with (P : Word n k → Prop) :
    (Fintype.card {w // valid w ∧ P w} : ℤ) =
      ∑ s ∈ (univ : Finset (Triple n)).powerset,
        (-1 : ℤ) ^ s.card * Fintype.card {w // forced s (entry w) ∧ P w} := by
  have h (w : Word n k) : (if valid w ∧ P w then (1 : ℤ) else 0) =
      ∑ s ∈ (univ : Finset (Triple n)).powerset,
        if P w then ∏ t ∈ s, mark w t else 0 := by
    by_cases hp : P w
    · simpa [hp] using indicator w
    · simp [hp]
  rw [Fintype.card_subtype, ← sum_boole]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.card_subtype, ← sum_boole, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases hp : P w
  · rw [ite_eq_left hp]
    unfold mark
    rw [prod_ite_zero, prod_const]
    simp [forced, hp]
  · simp [hp]

/-- Choices in a forced block with two specified entries. -/
def pinChoice (s : Finset (Triple n)) (k : ℕ) (i j : Fin n) (u v : ℕ)
    (B : Block s) (z : Fin (width k B)) : Prop :=
  (B = block s i → (right B).val + z.val = u) ∧
  (B = block s j → (right B).val + z.val = v)

theorem count_forced_pinned (s : Finset (Triple n)) (k : ℕ) (i j : Fin n) (u v : ℕ) :
    Fintype.card {w : Word n k // forced s (entry w) ∧ entry w i = u ∧ entry w j = v} =
      ∏ B : Block s, Fintype.card {z // pinChoice s k i j u v B z} := by
  rw [← Fintype.card_pi]
  apply Fintype.card_congr
  refine (Equiv.subtypeSubtypeEquivSubtypeInter (fun w : Word n k => forced s (entry w))
    (fun w => entry w i = u ∧ entry w j = v)).symm.trans ?_
  refine (Equiv.subtypeEquiv (choices s k) ?_).trans
    (Equiv.subtypePiEquivPi (p := pinChoice s k i j u v))
  intro w
  have e (l : Fin n) :
      (right (block s l)).val + ((choices s k w) (block s l)).val = entry w.val l :=
    same w.property (extremes (block s l)).2
  constructor
  · rintro ⟨hi, hj⟩ B
    constructor
    · rintro rfl
      exact (e i).trans hi
    · rintro rfl
      exact (e j).trans hj
  · intro h
    exact ⟨(e i).symm.trans ((h _).1 rfl), (e j).symm.trans ((h _).2 rfl)⟩

def blockPoly (s : Finset (Triple n)) : ℤ[X] :=
  ∏ B : Block s, (X + C ((left B).val + 1 - ((right B).val : ℤ)))

def rowPolynomial (n : ℕ) : ℤ[X] :=
  ∑ s ∈ (univ : Finset (Triple n)).powerset, C ((-1 : ℤ) ^ s.card) * blockPoly s

/-- Removing the truncations is legitimate as soon as k ≥ n - 2. -/
theorem count_eq_row (n k : ℕ) (h : n ≤ k + 2) :
    (count n k : ℤ) = (rowPolynomial n).eval (k : ℤ) := by
  rw [inclusion_exclusion, rowPolynomial, eval_finsetSum]
  refine sum_congr rfl fun s _ => ?_
  rw [eval_mul, eval_C, blockPoly, eval_prod]
  congr 1
  refine prod_congr rfl fun B _ => ?_
  rw [eval_add, eval_X, eval_C]
  have := (right B).isLt
  unfold width
  omega

private theorem block_degree (s : Finset (Triple n)) :
    (blockPoly s).natDegree = Fintype.card (Block s) := by
  unfold blockPoly
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
  simp only [natDegree_X_add_C, sum_const, card_univ, smul_eq_mul, mul_one]

private theorem block_monic (s : Finset (Triple n)) : (blockPoly s).Monic :=
  monic_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)

private theorem singletons (n : ℕ) :
    Fintype.card (Block (∅ : Finset (Triple n))) = n := by
  have h : Function.Injective (block (∅ : Finset (Triple n))) := by
    intro i j h
    exact Fin.ext (same (f := Fin.val) (by simp [forced]) h)
  exact (Fintype.card_of_bijective ⟨h, Quotient.mk_surjective⟩).symm.trans (Fintype.card_fin n)

private theorem fewer_blocks (s : Finset (Triple n)) (hs : s ≠ ∅) :
    Fintype.card (Block s) < n := by
  obtain ⟨t, ht⟩ := nonempty_iff_ne_empty.mpr hs
  have h : ¬Function.Injective (block s) :=
    fun inj => (ne_of_lt t.property.1) (inj (joined t ht).1)
  simpa using Fintype.card_lt_of_surjective_not_injective _ Quotient.mk_surjective h

/-- Only the empty set of equalities contributes to the highest power. -/
theorem row_monic_degree (n : ℕ) :
    (rowPolynomial n).Monic ∧ (rowPolynomial n).natDegree = n := by
  have degree : (rowPolynomial n).natDegree ≤ n := by
    refine natDegree_sum_le_of_forall_le _ _ fun s _ => ?_
    apply (natDegree_C_mul_le _ _).trans
    rw [block_degree]
    by_cases hs : s = ∅
    · rw [hs, singletons]
    · exact (fewer_blocks s hs).le
  have coeff : (rowPolynomial n).coeff n = 1 := by
    unfold rowPolynomial
    rw [finsetSum_coeff, sum_eq_single_of_mem ∅ (by simp)]
    · simp only [card_empty, pow_zero, map_one, one_mul]
      have h := (block_monic (∅ : Finset (Triple n))).coeff_natDegree
      rwa [block_degree, singletons] at h
    · intro s _ hs
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rw [block_degree]; exact fewer_blocks s hs),
        mul_zero]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n degree coeff,
    natDegree_eq_of_le_of_coeff_ne_zero degree (by simp [coeff])⟩

/-- To certify a proposed row polynomial, check n+1 consecutive widths
in the polynomial range. The first width may be chosen freely there. -/
theorem row_of_certificate {n first : ℕ} (p : ℤ[X]) (hp : p.natDegree ≤ n)
    (hfirst : n ≤ first + 2)
    (h : ∀ i : Fin (n+1), (count n (first+i.val) : ℤ) = p.eval (↑(first+i.val : ℕ))) :
    rowPolynomial n = p := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _
    (f := fun i : Fin (n+1) => ((first+i.val : ℕ) : ℤ))
  · intro i j hij
    exact Fin.ext (Nat.add_left_cancel (Int.ofNat_inj.mp hij))
  · intro i
    rw [← count_eq_row n (first+i.val) (by omega)]
    exact h i
  · rw [Fintype.card_fin, (row_monic_degree n).2]
    omega

end ConjectureLab.ShiftedArraysTable

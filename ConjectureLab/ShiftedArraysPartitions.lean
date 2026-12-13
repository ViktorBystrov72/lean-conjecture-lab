module

public import ConjectureLab.ShiftedArraysRows
import Mathlib.Data.Nat.Choose.Basic

/-! # The sum over set partitions for OEIS A250351

Choose the block containing the least remaining position. For any fixed
array, the choices from its equal-value class cancel unless that class has
size one or two. This proves the recursive formula used by partition_count.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable
namespace Partitions

open Finset
open scoped Classical

variable {n k : ℕ}

/-- The contribution of a block depends only on its size and span. -/
def weight : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | m+3 => -((m:ℤ)+2) * weight (m+2) - ((m+2).choose 2 : ℤ) * weight (m+1)

private theorem weight_step (m : ℕ) :
    weight (m+1) + (m : ℤ) * weight m + (m.choose 2 : ℤ) * weight (m-1) =
      if m ≤ 1 then 1 else 0 := by
  match m with
  | 0 | 1 => decide
  | m+2 =>
    rw [weight, ite_eq_right (by omega), show m + 2 - 1 = m + 1 from rfl]
    push_cast
    ring

private theorem fixed_size (s : Finset (Fin n)) (j : ℕ) :
    (∑ t ∈ s.powerset, if t.card = j then weight ((s \ t).card + 1) else 0) =
      (s.card.choose j : ℤ) * weight (s.card - j + 1) := by
  rw [← sum_filter, ← powersetCard_eq_filter]
  rw [← card_powersetCard, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨h, e⟩ := mem_powersetCard.mp ht
  rw [card_sdiff_of_subset h, e]

/-- After choosing the block of a fixed element, at most two other
elements of its class may remain. -/
theorem class_sum (s : Finset (Fin n)) :
    (∑ b ∈ s.powerset, if (s \ b).card ≤ 2 then weight (b.card+1) else 0) =
      if s.card ≤ 1 then 1 else 0 := by
  calc
    _ = ∑ t ∈ s.powerset, if t.card ≤ 2 then weight ((s \ t).card+1) else 0 := by
      refine sum_bij' (fun b _ => s \ b) (fun b _ => s \ b)
        (fun _ _ => mem_powerset.mpr sdiff_subset)
        (fun _ _ => mem_powerset.mpr sdiff_subset)
        (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h))
        (fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)) ?_
      intro b hb
      rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hb)]
    _ = ∑ t ∈ s.powerset,
        ((if t.card = 0 then weight ((s \ t).card+1) else 0) +
         (if t.card = 1 then weight ((s \ t).card+1) else 0) +
         (if t.card = 2 then weight ((s \ t).card+1) else 0)) := by
      refine sum_congr rfl fun t _ => ?_
      split_ifs <;> omega
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, fixed_size, fixed_size, fixed_size,
        Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero, Nat.cast_one, one_mul]
      match hm : s.card with
      | 0 | 1 => decide
      | m+2 => exact weight_step (m+2)

private def hits (w : Word n k) (s : Finset (Fin n)) (v : ℕ) :=
  s.filter fun j => entry w j = v

private def good (w : Word n k) (s : Finset (Fin n)) : Prop :=
  ∀ v, (hits w s v).card ≤ 2

private def pad (w : Word n k) (s : Finset (Fin n)) : Prop :=
  ∀ j ∉ s, w j = 0

private theorem good_sdiff (w : Word n k) (s : Finset (Fin n)) (v : ℕ)
    (b : Finset (Fin n)) (hb : b ⊆ hits w s v) :
    good w (s \ b) ↔ (hits w s v \ b).card ≤ 2 ∧ ∀ u ≠ v, (hits w s u).card ≤ 2 := by
  have eq (u) : hits w (s \ b) u = hits w s u \ b := by
    ext j
    simp only [hits, mem_filter, mem_sdiff]
    tauto
  have other (u) (hu : u ≠ v) : hits w (s \ b) u = hits w s u := by
    rw [eq]
    ext j
    rw [mem_sdiff]
    exact and_iff_left_of_imp fun h h' =>
      hu (((mem_filter.mp h).2).symm.trans ((mem_filter.mp (hb h')).2))
  constructor
  · exact fun h => ⟨eq v ▸ h v, fun u hu => other u hu ▸ h u⟩
  · rintro ⟨h, g⟩ u
    by_cases hu : u = v
    · rw [hu, eq]
      exact h
    · rw [other _ hu]
      exact g _ hu

private theorem good_insert (w : Word n k) (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
    good w (insert i s) ↔
      (hits w s (entry w i)).card ≤ 1 ∧ ∀ u ≠ entry w i, (hits w s u).card ≤ 2 := by
  have h₁ : (hits w (insert i s) (entry w i)).card = (hits w s (entry w i)).card + 1 := by
    simp [hits, filter_insert, hi]
  have h₂ (u) (hu : u ≠ entry w i) : hits w (insert i s) u = hits w s u := by
    simp [hits, filter_insert, Ne.symm hu]
  constructor
  · intro h
    exact ⟨by have := h (entry w i); omega, fun u hu => h₂ u hu ▸ h u⟩
  · rintro ⟨h, g⟩ u
    by_cases hu : u = entry w i
    · rw [hu, h₁]
      omega
    · rw [h₂ _ hu]
      exact g _ hu

private def Selected (w : Word n k) (s : Finset (Fin n)) (i : Fin n)
    (b : Finset (Fin n)) : Prop :=
  pad w (insert i s) ∧ (∀ j ∈ b, entry w j = entry w i) ∧ good w (s \ b)

private theorem indicator (w : Word n k) (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
    (if pad w (insert i s) ∧ good w (insert i s) then (1 : ℤ) else 0) =
      ∑ b ∈ s.powerset, if Selected w s i b then weight (b.card+1) else 0 := by
  by_cases hp : pad w (insert i s)
  · let a := hits w s (entry w i)
    have ha : a ⊆ s := filter_subset _ _
    have hsub : a.powerset ⊆ s.powerset := powerset_mono.mpr ha
    rw [← sum_subset hsub (by
      intro b h g
      refine ite_eq_right fun h' => g (mem_powerset.mpr fun j hj => ?_)
      exact mem_filter.mpr ⟨mem_powerset.mp h hj, h'.2.1 j hj⟩)]
    simp only [good_insert w s i hi, hp, true_and]
    have hsel (b) (hb : b ∈ a.powerset) :
        Selected w s i b ↔ (a \ b).card ≤ 2 ∧ ∀ u ≠ entry w i, (hits w s u).card ≤ 2 := by
      have hm (j) (hj : j ∈ b) : entry w j = entry w i :=
        (mem_filter.mp (mem_powerset.mp hb hj)).2
      rw [Selected, and_iff_right hp, and_iff_right hm, good_sdiff w s _ _ (mem_powerset.mp hb)]
    by_cases g : ∀ u ≠ entry w i, (hits w s u).card ≤ 2
    · simp only [and_iff_left g]
      rw [← class_sum]
      exact sum_congr rfl fun b hb => by simp only [hsel b hb, and_iff_left g, a]
    · rw [ite_eq_right (fun h => g h.2)]
      exact (sum_eq_zero fun b hb => ite_eq_right fun h => g ((hsel b hb).mp h).2).symm
  · simp [hp, Selected]

variable {s b : Finset (Fin n)} {i : Fin n}

/-- Endpoints of the block obtained by adjoining i to b. -/
def first (i : Fin n) (b : Finset (Fin n)) :=
  (insert i b).min' (insert_nonempty i b)

def last (i : Fin n) (b : Finset (Fin n)) :=
  (insert i b).max' (insert_nonempty i b)

/-- The number of common values. Natural subtraction clips at zero. -/
def choices (k : ℕ) (i : Fin n) (b : Finset (Fin n)) :=
  (first i b).val + k + 1 - (last i b).val

private theorem on_block {w : Word n k} (h : Selected w s i b)
    {j} (hj : j ∈ insert i b) : entry w j = entry w i := by
  rcases mem_insert.mp hj with rfl | hj
  · rfl
  · exact h.2.1 _ hj

private def pick (w : Word n k) (h : Selected w s i b) : Fin (choices k i b) :=
  ⟨(w (last i b)).val, by
    have e := (on_block h (show first i b ∈ insert i b from min'_mem _ _)).trans
      (on_block h (show last i b ∈ insert i b from max'_mem _ _)).symm
    unfold entry at e
    unfold choices
    have := (w (first i b)).isLt
    omega⟩

private def offset (t : Fin (choices k i b)) (j : Fin n) (hj : j ∈ insert i b) : Fin (k+1) :=
  ⟨(last i b).val + t.val - j.val, by
    have hl : (first i b).val ≤ j.val := min'_le _ _ hj
    have ht := t.isLt
    unfold choices at ht
    omega⟩

private def adjoin (t : Fin (choices k i b)) (w : Word n k) : Word n k :=
  fun j => if h : j ∈ insert i b then offset t j h else w j

private theorem adjoin_inside (t : Fin (choices k i b)) (w : Word n k)
    {j : Fin n} (hj : j ∈ insert i b) : entry (adjoin t w) j = (last i b).val + t.val := by
  have hu : j.val ≤ (last i b).val := le_max' _ _ hj
  simp only [entry, adjoin, dite_eq_left hj, offset]
  omega

private def clear (s : Finset (Fin n)) (w : Word n k) : Word n k :=
  fun j => if j ∈ s then w j else 0

private theorem good_congr {w u : Word n k} (h : ∀ j ∈ s, w j = u j) :
    good w s ↔ good u s := by
  have e (v : ℕ) : hits w s v = hits u s v := by
    refine filter_congr fun j hj => ?_
    rw [entry, entry, h j hj]
  simp_rw [good, e]

private theorem outside (hi : i ∉ s) {j} (hj : j ∈ s \ b) : j ∉ insert i b := by
  obtain ⟨hj, hb⟩ := mem_sdiff.mp hj
  exact fun h => (mem_insert.mp h).elim (fun e => hi (e ▸ hj)) hb

private theorem adjoin_selected (hi : i ∉ s) (hb : b ⊆ s) (t : Fin (choices k i b))
    (w : Word n k) (h : pad w (s \ b) ∧ good w (s \ b)) :
    Selected (adjoin t w) s i b := by
  refine ⟨?_, ?_, (good_congr ?_).mpr h.2⟩
  · intro j hj
    have ho : j ∉ insert i b := fun g => hj (insert_subset_insert i hb g)
    rw [adjoin, dite_eq_right ho]
    exact h.1 _ (fun g => hj (mem_insert_of_mem (mem_sdiff.mp g).1))
  · intro j hj
    rw [adjoin_inside t w (mem_insert_of_mem hj), adjoin_inside t w (mem_insert_self i b)]
  · intro j hj
    rw [adjoin, dite_eq_right (outside hi hj)]

private def split (k : ℕ) (hi : i ∉ s) (hb : b ⊆ s) :
    {w : Word n k // Selected w s i b} ≃
      Fin (choices k i b) × {w : Word n k // pad w (s \ b) ∧ good w (s \ b)} where
  toFun w := (pick w w.property, ⟨clear (s \ b) w, by
    refine ⟨?_, (good_congr ?_).mpr w.property.2.2⟩
    · intro j hj
      rw [clear, ite_eq_right hj]
    · intro j hj
      rw [clear, ite_eq_left hj]⟩)
  invFun p := ⟨adjoin p.1 p.2.val, adjoin_selected hi hb p.1 p.2.val p.2.property⟩
  left_inv w := by
    apply Subtype.ext
    funext j
    change adjoin (pick w.val w.property) (clear (s \ b) w.val) j = w.val j
    by_cases hj : j ∈ insert i b
    · have e := (on_block w.property hj).trans
        (on_block w.property (show last i b ∈ insert i b from max'_mem _ _)).symm
      unfold entry at e
      apply Fin.ext
      simp only [adjoin, dite_eq_left hj, pick, offset]
      omega
    · rw [adjoin, dite_eq_right hj, clear]
      split
      · rfl
      · rename_i ho
        exact (w.property.1 j (by
          simp only [mem_sdiff, mem_insert] at ho hj ⊢
          tauto)).symm
  right_inv p := by
    apply Prod.ext
    · apply Fin.ext
      have e := adjoin_inside p.1 p.2.val (show last i b ∈ insert i b from max'_mem _ _)
      exact Nat.add_left_cancel e
    · apply Subtype.ext
      funext j
      change clear (s \ b) (adjoin p.1 p.2.val) j = p.2.val j
      by_cases hj : j ∈ s \ b
      · rw [clear, ite_eq_left hj, adjoin, dite_eq_right (outside hi hj)]
      · rw [clear, ite_eq_right hj, p.2.property.1 j hj]

private def total (k : ℕ) (s : Finset (Fin n)) : ℤ :=
  Fintype.card {w : Word n k // pad w s ∧ good w s}

private theorem total_insert (k : ℕ) (hi : i ∉ s) :
    total k (insert i s) =
      ∑ b ∈ s.powerset, weight (b.card+1) * (choices k i b : ℤ) * total k (s \ b) := by
  rw [total, Fintype.card_subtype, ← sum_boole]
  simp_rw [indicator _ s i hi]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have h := Fintype.card_congr (split k hi (mem_powerset.mp ht))
  rw [Fintype.card_prod, Fintype.card_fin] at h
  rw [mul_assoc, total, ← Nat.cast_mul, ← h, Fintype.card_subtype, ← sum_boole, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : Selected w s i t <;> simp [hw]

private theorem total_empty (n k : ℕ) : total k (∅ : Finset (Fin n)) = 1 := by
  have h (w : Word n k) : pad w ∅ ∧ good w ∅ ↔ w = 0 := by
    simp [pad, good, hits, funext_iff]
  simp [total, h]

private theorem smaller (h : s.Nonempty) (b : Finset (Fin n)) :
    (s.erase (s.min' h) \ b) ⊂ s :=
  ⟨fun _ hj => (mem_erase.mp (mem_sdiff.mp hj).1).2, fun g =>
    (mem_erase.mp (mem_sdiff.mp (g (min'_mem s h))).1).1 rfl⟩

/-- Each partition appears once. The block of the least element consists
of that element and a subset of the other positions. -/
def partitionSum (k : ℕ) (s : Finset (Fin n)) : ℤ :=
  if h : s.Nonempty then
    let i := s.min' h
    ∑ b ∈ (s.erase i).powerset,
      weight (b.card+1) * (choices k i b : ℤ) * partitionSum k (s.erase i \ b)
  else 1
termination_by s.card
decreasing_by exact card_lt_card (smaller h _)

private theorem total_eq (k : ℕ) (s : Finset (Fin n)) :
    total k s = partitionSum k s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [partitionSum]
    split
    · rename_i h
      let i := s.min' h
      have he := total_insert k (notMem_erase i s)
      rw [insert_erase (min'_mem s h)] at he
      rw [he]
      refine sum_congr rfl fun b _ => ?_
      rw [ih _ (smaller h b)]
    · rename_i h
      rw [not_nonempty_iff_eq_empty.mp h, total_empty]

/-- The partition formula holds for every length and every width, with
the empty partition contributing one. -/
theorem count_eq_partition_sum (n k : ℕ) :
    (count n k : ℤ) = partitionSum k (univ : Finset (Fin n)) := by
  rw [← total_eq, count, total]
  have h (w : Word n k) : pad w univ ∧ good w univ ↔ valid w := by
    simp [valid_iff, pad, good, hits]
  simp only [h]

end Partitions
end ConjectureLab.ShiftedArraysTable

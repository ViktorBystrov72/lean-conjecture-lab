module

public import ConjectureLab.ShiftedArraysFormulas

/-! # The exact cutoff for the polynomial rows of OEIS A250351

Pin both endpoints to central values. The difference between equal and
distinct pins isolates the terms of inclusion-exclusion in which the two
endpoints are forced to agree. Merging two consecutive central values
counts the same difference using shorter rows.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable
open Finset Polynomial
open scoped Classical

abbrev validWord (n k : ℕ) := {w : Word n k // valid w}

namespace Pins
variable {n k a : ℕ}

private def occ (w : Word n k) (v : ℕ) := univ.filter (fun i => entry w i = v)

@[simp] private theorem mem_occ (w : Word n k) (v : ℕ) (i : Fin n) :
    i ∈ occ w v ↔ entry w i = v := by simp [occ]

private def merge (h₁ : n ≤ a+1) (h₂ : a ≤ k) (w : Word n (k+1)) (i : Fin n) : Fin (k+1) :=
  ⟨(if entry w i ≤ a then entry w i else entry w i - 1) - i.val, by
    have := (w i).isLt
    unfold entry
    split <;> omega⟩

private def spread (a : ℕ) (w : Word n k) (s : Finset (Fin n)) (i : Fin n) : Fin (k+2) :=
  ⟨if entry w i < a ∨ (entry w i = a ∧ i ∈ s) then (w i).val else (w i).val+1, by
    have := (w i).isLt
    split <;> omega⟩

variable (h₁ : n ≤ a+1) (h₂ : a ≤ k)

private theorem merge_entry (w : Word n (k+1)) (i : Fin n) :
    entry (merge h₁ h₂ w) i = if entry w i ≤ a then entry w i else entry w i - 1 := by
  by_cases h : i.val + (w i).val ≤ a <;> simp [entry, merge, h]
  omega

private theorem spread_entry (w : Word n k) (s : Finset (Fin n)) (i : Fin n) :
    entry (spread a w s) i =
      if entry w i < a ∨ (entry w i = a ∧ i ∈ s) then entry w i else entry w i + 1 := by
  by_cases h : i.val + (w i).val < a ∨ (i.val + (w i).val = a ∧ i ∈ s) <;>
    simp [entry, spread, h, Nat.add_assoc]

private theorem word_ext {x y : Word n k} (h : ∀ i, entry x i = entry y i) : x = y := by
  funext i
  exact Fin.ext (Nat.add_left_cancel (h i))

private theorem merge_spread (w : Word n k) (s : Finset (Fin n)) :
    merge h₁ h₂ (spread a w s) = w := by
  apply word_ext
  intro i
  rw [merge_entry, spread_entry]
  split_ifs <;> omega

private theorem spread_merge (w : Word n (k+1)) :
    spread a (merge h₁ h₂ w) (occ w a) = w := by
  apply word_ext
  intro i
  simp only [spread_entry, merge_entry, mem_occ]
  split_ifs <;> omega

private theorem occ_spread (w : Word n k) {s : Finset (Fin n)} (hs : s ⊆ occ w a) :
    occ (spread a w s) a = s ∧ occ (spread a w s) (a+1) = occ w a \ s := by
  constructor <;> ext i <;> simp only [mem_sdiff, mem_occ, spread_entry]
  all_goals
    have he (h : i ∈ s) := (mem_occ w a i).mp (hs h)
    by_cases h : i ∈ s
    · simp [h, he h]
    · simp [h]; split <;> omega

private theorem occ_merge (w : Word n (k+1)) :
    occ (merge h₁ h₂ w) a = occ w a ∪ occ w (a+1) := by
  ext i
  simp only [mem_occ, merge_entry, mem_union]
  split_ifs <;> omega

private def Good (a : ℕ) (P : ℕ → ℕ → Prop) (w : Word n k) : Prop :=
  valid w ∧ P (occ w a).card (occ w (a+1)).card

private def modes (P : ℕ → ℕ → Prop) (t : Finset (Fin n)) :=
  t.powerset.filter fun s => P s.card (t \ s).card

private theorem merge_valid (w : Word n (k+1))
    (hw : valid w) (hc : (occ w a).card + (occ w (a+1)).card ≤ 2) :
    valid (merge h₁ h₂ w) := by
  apply (valid_iff _).mpr
  intro v
  change (occ _ v).card ≤ 2
  by_cases he : v = a
  · rw [he, occ_merge]
    exact (card_union_le ..).trans hc
  · have h : occ (merge h₁ h₂ w) v = occ w (if v < a then v else v+1) := by
      ext i
      simp only [mem_occ, merge_entry]
      split_ifs <;> omega
    rw [h]
    exact (valid_iff w).mp hw _

private theorem spread_good {w : Word n k} (hw : valid w) (P : ℕ → ℕ → Prop)
    {s : Finset (Fin n)} (hs : s ∈ modes P (occ w a)) :
    Good a P (spread a w s) := by
  obtain ⟨ht, hp⟩ := mem_filter.mp hs
  have hsub := mem_powerset.mp ht
  obtain ⟨hl, hr⟩ := occ_spread w hsub
  unfold Good
  rw [hl, hr]
  refine ⟨(valid_iff _).mpr ?_, hp⟩
  intro v
  change (occ _ v).card ≤ 2
  have hc (j) : (occ w j).card ≤ 2 := (valid_iff _).mp hw j
  by_cases he : v = a
  · rw [he, hl]
    exact (card_le_card hsub).trans (hc _)
  by_cases he' : v = a+1
  · rw [he', hr]
    exact (card_le_card sdiff_subset).trans (hc _)
  have h : occ (spread a w s) v = occ w (if v < a then v else v-1) := by
    ext i
    simp only [mem_occ, spread_entry]
    split_ifs <;> omega
  rw [h]
  exact hc _

private theorem occ_modes {w : Word n (k+1)} {P : ℕ → ℕ → Prop} (h : Good a P w) :
    occ w a ∈ modes P (occ (merge h₁ h₂ w) a) := by
  have he : occ (merge h₁ h₂ w) a \ occ w a = occ w (a+1) := by
    rw [occ_merge]
    ext i
    simp only [mem_sdiff, mem_union, mem_occ]
    omega
  apply mem_filter.mpr
  rw [he, mem_powerset, occ_merge]
  exact ⟨subset_union_left, h.2⟩

include h₁ h₂ in
private theorem split_value (P : ℕ → ℕ → Prop) (hp : ∀ i j, P i j → i+j ≤ 2) :
    Fintype.card {w : Word n (k+1) // Good a P w} =
      ∑ y : validWord n k, (modes P (occ y.val a)).card := by
  let f : {w : Word n (k+1) // Good a P w} → validWord n k :=
    fun w => ⟨merge h₁ h₂ w.val, merge_valid h₁ h₂ _ w.property.1 (hp _ _ w.property.2)⟩
  rw [← card_univ, card_eq_sum_card_fiberwise (t := univ) (f := f)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun y _ => ?_
  refine card_bij (fun w _ => occ w.val a) ?_ ?_ ?_
  · intro w hw
    rw [← (mem_filter.mp hw).2]
    exact occ_modes h₁ h₂ w.property
  · intro w hw u hu he
    have hm : merge h₁ h₂ w.val = merge h₁ h₂ u.val :=
      congrArg Subtype.val ((mem_filter.mp hw).2.trans (mem_filter.mp hu).2.symm)
    apply Subtype.ext
    calc
      w.val = spread a (merge h₁ h₂ w.val) (occ w.val a) := (spread_merge h₁ h₂ _).symm
      _ = _ := by rw [hm, he, spread_merge]
  · intro s hs
    refine ⟨⟨spread a y.val s, spread_good y.property P hs⟩, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_univ _, Subtype.ext (merge_spread h₁ h₂ _ _)⟩
    · exact (occ_spread y.val (mem_powerset.mp (mem_filter.mp hs).1)).1

private def rightEmpty (i j : ℕ) := i ≤ 2 ∧ j = 0
private def leftEmpty (i j : ℕ) := i = 0 ∧ j ≤ 2
private def separate (i j : ℕ) := i ≤ 1 ∧ j ≤ 1

private theorem one_right {t : Finset (Fin n)} (ht : t.card ≤ 2) :
    (modes rightEmpty t).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨t, ?_⟩
  ext s
  simp only [modes, mem_filter, mem_powerset, rightEmpty, card_eq_zero,
    sdiff_eq_empty_iff_subset, mem_singleton]
  exact ⟨fun h => Subset.antisymm h.1 h.2.2, by rintro rfl; exact ⟨Subset.rfl, ht, Subset.rfl⟩⟩

private theorem one_left {t : Finset (Fin n)} (ht : t.card ≤ 2) :
    (modes leftEmpty t).card = 1 := by
  apply card_eq_one.mpr
  refine ⟨∅, ?_⟩
  ext s
  simp only [modes, mem_filter, mem_powerset, leftEmpty, card_eq_zero, mem_singleton]
  exact ⟨fun h => h.2.1, by rintro rfl; simp [ht]⟩

private theorem separate_card {t : Finset (Fin n)} (ht : t.card ≤ 2) :
    (modes separate t).card + (if t = ∅ then 1 else 0) = 2 := by
  by_cases h : t.card = 2
  · have e : modes separate t = t.powersetCard 1 := by
      ext s
      rw [modes, mem_filter, mem_powerset, mem_powersetCard, separate]
      by_cases hs : s ⊆ t
      · have := card_sdiff_add_card_eq_card hs
        rw [and_iff_right hs, and_iff_right hs]
        omega
      · simp [hs]
    have hn : t ≠ ∅ := by intro he; simp [he] at h
    rw [e, card_powersetCard, h, ite_eq_right hn]
    decide
  · have e : modes separate t = t.powerset := by
      apply filter_true_of_mem
      intro s hs
      have := card_sdiff_add_card_eq_card (mem_powerset.mp hs)
      unfold separate
      omega
    rw [e, card_powerset]
    by_cases he : t = ∅
    · simp [he]
    · have hh := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
      rw [ite_eq_right he, show t.card = 1 by omega]
      decide

include h₁ h₂ in
private theorem avoid_count :
    Fintype.card {w : validWord n (k+1) // occ w.val a = ∅} = count n k := by
  have e : Fintype.card {w : Word n (k+1) // Good a leftEmpty w} = count n k := by
    rw [split_value h₁ h₂ leftEmpty (by unfold leftEmpty; intros; omega)]
    have ht (w : validWord n k) : (modes leftEmpty (occ w.val a)).card = 1 :=
      one_left ((valid_iff _).mp w.property a)
    simp [ht, count, validWord]
  rw [← e]
  apply Fintype.card_congr
  refine (Equiv.subtypeSubtypeEquivSubtypeInter (valid (n := n) (k := k+1))
    (fun w => occ w a = ∅)).trans (Equiv.subtypeEquivRight ?_)
  intro w
  simp only [Good, leftEmpty, card_eq_zero]
  exact ⟨fun h => ⟨h.1, h.2, (valid_iff _).mp h.1 _⟩, fun h => ⟨h.1,h.2.1⟩⟩

include h₁ h₂ in
private theorem equal_count :
    Fintype.card {w : Word n (k+1) // Good a rightEmpty w} = count n k := by
  rw [split_value h₁ h₂ rightEmpty (by unfold rightEmpty; intros; omega)]
  have ht (w : validWord n k) : (modes rightEmpty (occ w.val a)).card = 1 :=
    one_right ((valid_iff _).mp w.property a)
  simp [ht, count, validWord]

include h₁ h₂ in
private theorem distinct_count :
    Fintype.card {w : Word n (k+2) // Good a separate w} + count n k = 2 * count n (k+1) := by
  rw [split_value h₁ (show a ≤ k+1 by omega) separate (by unfold separate; intros; omega),
    ← avoid_count h₁ h₂, Fintype.card_subtype, card_filter, ← sum_add_distrib]
  have ht (w : validWord n (k+1)) : (modes separate (occ w.val a)).card +
      (if occ w.val a = ∅ then 1 else 0) = 2 := separate_card ((valid_iff _).mp w.property a)
  simp [ht, count, validWord, Nat.mul_comm]

/-! ## The two endpoint counts -/

private def wrap (u : Fin (k+1)) (w : Word n k) : Word (n+2) k :=
  Fin.cons u (Fin.snoc w 0)

private theorem wrap_last (u : Fin (k+1)) (w : Word n k) :
    entry (wrap u w) (Fin.last (n+1)) = n+1 := by
  change entry (wrap u w) (Fin.last n).succ = _
  simp [entry, wrap]

private theorem wrap_occ (u : Fin (k+1)) (w : Word n k) (v : ℕ) :
    (occ (wrap u w) v).card =
      (if u.val = v then 1 else 0) +
      ((∑ i : Fin n, if entry w i + 1 = v then 1 else 0) + (if n+1 = v then 1 else 0)) := by
  rw [occ, card_filter, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp [wrap, entry, Nat.succ_add]
  rw [card_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i.val + (w i).val + 1 = v <;> simp [h]

private theorem wrap_valid (u : Fin (k+1)) (w : Word (a+1) k)
    (h : u.val = a+1 ∨ u.val = a+2) :
    valid (wrap u w) ↔ Good a (if u.val = a+1 then separate else rightEmpty) w := by
  have count_at (v : ℕ) : (occ (wrap u w) (v+1)).card =
      (if u.val = v+1 then 1 else 0) +
        ((occ w v).card + (if a+1 = v then 1 else 0)) := by
    rw [wrap_occ, occ, card_filter]
    simp
  constructor
  · intro hv
    have hh (v : ℕ) : (occ (wrap u w) (v+1)).card ≤ 2 := (valid_iff _).mp hv (v+1)
    simp_rw [count_at] at hh
    constructor
    · apply (valid_iff _).mpr
      intro v
      change (occ _ _).card ≤ 2
      have := hh v
      omega
    · have h₀ := hh a
      have h₁ := hh (a+1)
      rcases h with h | h <;> simp [h, separate, rightEmpty, -card_eq_zero] at h₀ h₁ ⊢ <;> omega
  · rintro ⟨hv, hp⟩
    apply (valid_iff _).mpr
    intro v
    change (occ _ _).card ≤ 2
    cases v with
    | zero =>
      rw [wrap_occ]
      have hn : u.val ≠ 0 := by omega
      simp [hn]
    | succ v =>
      rw [count_at]
      have hh : (occ w v).card ≤ 2 := (valid_iff _).mp hv v
      by_cases he : v = a
      · subst v
        rcases h with h | h <;> simp [h, separate, rightEmpty, -card_eq_zero] at hp ⊢ <;> omega
      by_cases he' : v = a+1
      · subst v
        rcases h with h | h <;> simp [h, separate, rightEmpty, -card_eq_zero] at hp ⊢ <;> omega
      split_ifs <;> omega

private abbrev Pinned (m k u : ℕ) :=
  {w : Word (m+2) k // valid w ∧ entry w 0 = u ∧ entry w (Fin.last (m+1)) = m+1}

private theorem pinned_card {l : ℕ} (u : Fin (l+2)) (h : u.val = a+1 ∨ u.val = a+2) :
    Fintype.card (Pinned (a+1) (l+1) u.val) =
      Fintype.card {w : Word (a+1) (l+1) //
        Good a (if u.val = a+1 then separate else rightEmpty) w} := by
  symm
  let f : {w : Word (a+1) (l+1) // Good a (if u.val = a+1 then separate else rightEmpty) w} →
      Pinned (a+1) (l+1) u.val := fun w =>
        ⟨wrap u w.val, (wrap_valid _ _ h).mpr w.property, by simp [wrap, entry], wrap_last _ _⟩
  apply Fintype.card_of_bijective (f := f)
  constructor
  · intro w z he
    apply Subtype.ext
    funext i
    have e := congrArg (fun p => p.val i.castSucc.succ) he
    simpa [f, wrap] using e
  · intro x
    let w : Word (a+1) (l+1) := fun i => x.val i.castSucc.succ
    have hw : wrap u w = x.val := by
      funext i
      cases i using Fin.cases with
      | zero =>
        have he := x.property.2.1
        apply Fin.ext
        simpa [entry, wrap] using he.symm
      | succ i =>
        cases i using Fin.lastCases with
        | last =>
          have e := x.property.2.2
          apply Fin.ext
          change _ = (x.val (Fin.last (a+1+1))).val
          simp only [entry, Fin.val_last] at e
          simp only [wrap, Fin.cons_succ, Fin.snoc_last, Fin.val_zero]
          omega
        | cast i => simp [wrap, w]
    refine ⟨⟨w, (wrap_valid _ _ h).mp ?_⟩, Subtype.ext hw⟩
    rw [hw]
    exact x.property.1

private theorem pin_difference (ha : a ≤ k) :
    (Fintype.card (Pinned (a+1) (k+2) (a+2)) : ℤ) -
      Fintype.card (Pinned (a+1) (k+2) (a+1)) =
      (count (a+1) k : ℤ) - count (a+1) (k+1) := by
  have he := pinned_card (a := a) (l := k+1) ⟨a+2, by omega⟩ (Or.inr rfl)
  have hd := pinned_card (a := a) (l := k+1) ⟨a+1, by omega⟩ (Or.inl rfl)
  simp only [Nat.succ_ne_self, ↓reduceIte] at he hd
  rw [he, hd, equal_count le_rfl (show a ≤ k+1 by omega)]
  have h := distinct_count le_rfl ha
  exact (show ∀ x y z : ℕ, x+y = 2*z → (z : ℤ) - x = (y : ℤ) - z by
    intro x y z h; omega) _ _ _ h

/-! ## Terms of inclusion-exclusion that tie the endpoints together -/

variable {m : ℕ}

private abbrev firstBlock (s : Finset (Triple (m+2))) := block s 0
private abbrev lastBlock (s : Finset (Triple (m+2))) := block s (Fin.last (m+1))

private theorem left_zero (s : Finset (Triple (m+2))) : (left (firstBlock s)).val = 0 := by
  exact Nat.eq_zero_of_le_zero (bounds (s := s) 0).1

private theorem at_right (s : Finset (Triple (m+2))) (B : Block s) :
    (right B).val = m+1 ↔ B = lastBlock s := by
  constructor
  · intro h
    have e : right B = Fin.last (m+1) := Fin.ext h
    exact (extremes B).2.symm.trans (congrArg (block s) e)
  · rintro rfl
    have hl := (bounds (s := s) (Fin.last (m+1))).2
    rw [Fin.val_last] at hl
    exact Nat.le_antisymm (Nat.le_of_lt_succ (right _).isLt) hl

private theorem at_left (s : Finset (Triple (m+2))) (B : Block s) :
    (left B).val = 0 ↔ B = firstBlock s := by
  constructor
  · intro h
    exact (extremes B).1.symm.trans (congrArg (block s) (show left B = 0 from Fin.ext h))
  · rintro rfl
    exact left_zero s

private abbrev choicesAt (s : Finset (Triple (m+2))) (k u : ℕ) (B : Block s) :=
  Fintype.card {z // pinChoice s k 0 (Fin.last (m+1)) u (m+1) B z}

private theorem pin_one (s : Finset (Triple (m+2))) (u : ℕ) (hu : u ≤ k)
    (hr : (right (firstBlock s)).val ≤ u)
    (ht : firstBlock s = lastBlock s → u = m+1) :
    choicesAt s k u (firstBlock s) = 1 := by
  rw [choicesAt, Fintype.card_subtype, card_eq_one]
  let z : Fin (width k (firstBlock s)) := ⟨u - (right (firstBlock s)).val, by
    rw [width, left_zero]
    omega⟩
  refine ⟨z, ?_⟩
  ext v
  rw [mem_filter, mem_singleton]
  constructor
  · intro h
    have he := h.2.1 rfl
    apply Fin.ext
    dsimp [z]
    omega
  · rintro rfl
    exact ⟨mem_univ _, by dsimp [z]; intro; omega, fun h => by dsimp [z]; rw [ht h]; omega⟩

private theorem forced_delta (s : Finset (Triple (m+2))) (hk : m+1 ≤ k) :
    (Fintype.card {w : Word (m+2) k // forced s (entry w) ∧
      entry w 0 = m+1 ∧ entry w (Fin.last (m+1)) = m+1} : ℤ) -
    Fintype.card {w : Word (m+2) k // forced s (entry w) ∧
      entry w 0 = m ∧ entry w (Fin.last (m+1)) = m+1} =
    if firstBlock s = lastBlock s then
      ∏ B ∈ univ.erase (firstBlock s), (width k B : ℤ) else 0 := by
  rw [count_forced_pinned, count_forced_pinned]
  change (↑(∏ B, choicesAt s k (m+1) B) : ℤ) - ↑(∏ B, choicesAt s k m B) = _
  have hle : (right (firstBlock s)).val ≤ m+1 := Nat.le_of_lt_succ (right _).isLt
  have hp := pin_one s (m+1) hk hle (fun _ => rfl)
  by_cases h : firstBlock s = lastBlock s
  · rw [ite_eq_left h, prod_eq_zero (mem_univ (firstBlock s)) (f := choicesAt s k m) (by
      rw [choicesAt, Fintype.card_subtype, card_eq_zero, filter_eq_empty_iff]
      intro x _ hx
      have he := hx.1 rfl
      have he' := hx.2 h
      omega)]
    rw [Nat.cast_zero, sub_zero, ← mul_prod_erase _ _ (mem_univ (firstBlock s)),
      hp, one_mul, Nat.cast_prod]
    refine prod_congr rfl fun B hB => ?_
    have hn := (mem_erase.mp hB).1
    have hn' : B ≠ lastBlock s := h ▸ hn
    rw [choicesAt, Fintype.card_subtype, filter_true_of_mem _, card_univ, Fintype.card_fin]
    exact fun _ _ => ⟨fun he => (hn he).elim, fun he => (hn' he).elim⟩
  · rw [ite_eq_right h, sub_eq_zero]
    congr 1
    refine prod_congr rfl fun B _ => ?_
    by_cases he : B = firstBlock s
    · subst B
      have hn := not_congr (at_right s (firstBlock s)) |>.mpr h
      exact hp.trans (pin_one s m (by omega) (by omega) (fun e => (h e).elim)).symm
    · apply Fintype.card_congr
      apply Equiv.subtypeEquivRight
      intro z
      simp only [pinChoice, show B ≠ block s 0 from he, false_implies, true_and]

private def tiedPoly (m : ℕ) : ℤ[X] :=
  ∑ s ∈ (univ : Finset (Triple (m+2))).powerset, C ((-1 : ℤ) ^ s.card) *
    (if firstBlock s = lastBlock s then
      ∏ B ∈ univ.erase (firstBlock s), (X + C ((left B).val + 1 - ((right B).val : ℤ)))
    else 0)

private theorem tied_eval (m k : ℕ) (hk : m ≤ k+1) :
    (tiedPoly m).eval (k : ℤ) =
      ∑ s ∈ (univ : Finset (Triple (m+2))).powerset, (-1 : ℤ) ^ s.card *
        (if firstBlock s = lastBlock s then
          ∏ B ∈ univ.erase (firstBlock s), (width k B : ℤ) else 0) := by
  rw [tiedPoly, eval_finsetSum]
  refine sum_congr rfl fun s _ => ?_
  rw [eval_mul, eval_C]
  by_cases h : firstBlock s = lastBlock s
  · rw [ite_eq_left h, ite_eq_left h, eval_prod]
    congr 1
    refine prod_congr rfl fun B hB => ?_
    have hl := (not_congr (at_left s B)).mpr (mem_erase.mp hB).1
    have := (right B).isLt
    rw [eval_add, eval_X, eval_C, width]
    omega
  · simp [h]

private theorem tied_pins (m k : ℕ) (hk : m+1 ≤ k) :
    (tiedPoly m).eval (k : ℤ) = (Fintype.card (Pinned m k (m+1)) : ℤ) -
      Fintype.card (Pinned m k m) := by
  have unique {α : Type} {i j : Fintype α} : @Fintype.card α i = @Fintype.card α j := by
    rw [Subsingleton.elim i j]
  have ie (u : ℕ) := inclusion_exclusion_with (fun w : Word (m+2) k =>
    entry w 0 = u ∧ entry w (Fin.last (m+1)) = m+1)
  refine (Eq.trans ?_ (congrArg₂ (· - ·) (ie (m+1)) (ie m)).symm).trans ?_
  · rw [tied_eval m k (by omega), ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [← mul_sub]
    congr 1
    refine Eq.trans (forced_delta s hk).symm ?_
    congr 2 <;> exact unique
  · congr 2 <;> exact unique

private theorem tied_eq (a : ℕ) :
    tiedPoly (a+1) = (rowPolynomial (a+1)).comp (X - C 2) -
      (rowPolynomial (a+1)).comp (X - C 1) := by
  apply eq_of_infinite_eval_eq
  let f : ℕ → ℤ := fun l => ((a+l+2 : ℕ) : ℤ)
  have hf : Function.Injective f := by intro i j he; unfold f at he; omega
  refine (Set.infinite_range_of_injective hf).mono ?_
  rintro _ ⟨l, rfl⟩
  change (tiedPoly (a+1)).eval (↑(a+l+2 : ℕ)) = _
  rw [tied_pins _ _ (by omega), pin_difference (show a ≤ a+l by omega),
    count_eq_row (a+1) (a+l) (by omega), count_eq_row (a+1) (a+l+1) (by omega),
    eval_sub, eval_comp, eval_comp, eval_sub, eval_sub, eval_X, eval_C, eval_C]
  unfold f
  congr 2 <;> omega

private theorem boundary (a : ℕ) :
    (rowPolynomial (a+3)).eval (a : ℤ) - (count (a+3) a : ℤ) = -(tiedPoly (a+1)).eval (a : ℤ) := by
  rw [inclusion_exclusion, rowPolynomial, eval_finsetSum, tied_eval _ _ le_rfl,
    ← sum_sub_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [eval_mul, eval_C, blockPoly, eval_prod, ← mul_sub, ← mul_neg]
  congr 1
  by_cases h : firstBlock s = lastBlock s
  · have hr := (at_right s _).mpr h
    have hw : width a (firstBlock s) = 0 := by rw [width, left_zero, hr]; omega
    rw [ite_eq_left h, prod_eq_zero (f := fun B => (width a B : ℤ)) (mem_univ (firstBlock s)) (by simp [hw]),
      sub_zero, ← mul_prod_erase _ _ (mem_univ (firstBlock s)), eval_add, eval_X, eval_C,
      left_zero, hr]
    have e : (a : ℤ) + ((↑(0 : ℕ) : ℤ) + 1 - ↑(a+1+1 : ℕ)) = -1 := by omega
    rw [e, neg_one_mul]
    congr 1
    refine prod_congr rfl fun B hB => ?_
    have hl := (not_congr (at_left s B)).mpr (mem_erase.mp hB).1
    have := (right B).isLt
    rw [eval_add, eval_X, eval_C, width]
    omega
  · rw [ite_eq_right h, neg_zero, sub_eq_zero]
    refine prod_congr rfl fun B _ => ?_
    have hg : (left B).val ≠ 0 ∨ (right B).val ≠ a+2 := by
      by_contra! he
      have e := (at_left s B).mp he.1
      exact h (e.symm.trans ((at_right s B).mp he.2))
    have := (right B).isLt
    rw [eval_add, eval_X, eval_C, width]
    omega

end Pins

/-- The error one step before the guaranteed polynomial range. -/
theorem boundary_identity (a : ℕ) :
    (rowPolynomial (a+3)).eval (a : ℤ) - (count (a+3) a : ℤ) =
      (rowPolynomial (a+1)).eval ((a : ℤ)-1) -
      (rowPolynomial (a+1)).eval ((a : ℤ)-2) := by
  rw [Pins.boundary, Pins.tied_eq, eval_sub, eval_comp, eval_comp,
    eval_sub, eval_sub, eval_X, eval_C, eval_C, neg_sub]

/-! ## Strict positivity of the boundary error -/

namespace Growth
variable {n k : ℕ}

private def widen (w : validWord n k) : validWord n (k+1) :=
  ⟨fun i => (w.val i).castSucc, w.property⟩

private def extend (w : validWord n k) : validWord (n+1) k := by
  let u : Word (n+1) k := Fin.snoc w.val (Fin.last k)
  refine ⟨u, ?_⟩
  have hs (i : Fin n) : entry u i.castSucc = entry w.val i := by
    simp [u, entry]
  have he : entry u (Fin.last n) = n+k := by simp [u, entry]
  rintro ⟨⟨i, j, l⟩, hij, hjl⟩
  change i < j at hij
  change j < l at hjl
  change ¬(entry u i = entry u j ∧ entry u j = entry u l)
  cases i using Fin.lastCases with
  | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
  | cast i =>
    cases j using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last _) hjl).elim
    | cast j =>
      cases l using Fin.lastCases with
      | last =>
        rw [hs, hs, he]
        intro h
        have := (w.val j).isLt
        unfold entry at h
        omega
      | cast l =>
        rw [hs, hs, hs]
        exact w.property ⟨(i,j,l), Fin.castSucc_lt_castSucc_iff.mp hij,
          Fin.castSucc_lt_castSucc_iff.mp hjl⟩

private theorem widen_injective : Function.Injective (widen (n := n) (k := k)) := by
  intro x y he
  apply Subtype.ext
  funext i
  exact Fin.ext (congrArg (fun w => (w.val i).val) he)

private theorem extend_injective : Function.Injective (extend (n := n) (k := k)) := by
  intro x y he
  apply Subtype.ext
  funext i
  simpa [extend] using congrArg (fun w => w.val i.castSucc) he

/-- Appending the largest possible offset is disjoint from widening. -/
private theorem step (n k : ℕ) :
    count (n+1) k + count n (k+1) ≤ count (n+1) (k+1) := by
  let f : validWord (n+1) k ⊕ validWord n (k+1) → validWord (n+1) (k+1) :=
    Sum.elim widen extend
  have ne (x : validWord (n+1) k) (y : validWord n (k+1)) : widen x ≠ extend y := by
    intro h
    have he := congrArg (fun w => (w.val (Fin.last n)).val) h
    simp [widen, extend] at he
    exact Nat.ne_of_lt (x.val (Fin.last n)).isLt he
  have hf : Function.Injective f := by
    rintro (x|x) (y|y) he
    · exact congrArg Sum.inl (widen_injective he)
    · exact (ne x y he).elim
    · exact (ne y x he.symm).elim
    · exact congrArg Sum.inr (extend_injective he)
  simpa only [Fintype.card_sum, count] using Fintype.card_le_of_injective f hf

private theorem two (n k : ℕ) :
    count (n+2) (k+1) + 2 * count n k ≤ count (n+2) (k+2) := by
  have hl : count n k ≤ count (n+1) k := Fintype.card_le_of_injective _ extend_injective
  have hw (j) : count n j ≤ count n (j+1) := Fintype.card_le_of_injective _ widen_injective
  have ht : count (n+1) k ≤ count (n+1) (k+1) := Fintype.card_le_of_injective _ widen_injective
  have h := step n (k+1)
  have h' := step (n+1) (k+1)
  have h₀ := hw k
  have h₁ := hw (k+1)
  change count (n+1+1) (k+1) + 2 * count n k ≤ count (n+1+1) (k+1+1)
  omega

end Growth

open Certificate

private theorem row_eval {n : ℕ} {cs : List ℤ} (h : RowFormula n cs) (p : ℤ[X])
    (hp : ∀ x : ℤ, value x cs = p.eval x) : rowPolynomial n = p := by
  apply eq_of_infinite_eval_eq
  let f : ℕ → ℤ := fun j => ((n+j : ℕ) : ℤ)
  have hf : Function.Injective f := by intro i j he; unfold f at he; omega
  refine (Set.infinite_range_of_injective hf).mono ?_
  rintro _ ⟨j, rfl⟩
  change (rowPolynomial n).eval (↑(n+j : ℕ)) = _
  rw [← count_eq_row n (n+j) (by omega), h _ (by omega), hp]

private theorem first_rows :
    rowPolynomial 1 = 1 + X ∧
    rowPolynomial 2 = 1 + X * (C 2 + X) ∧
    rowPolynomial 3 = C 2 + X * (C 2 + X * (C 3 + X)) := by
  refine ⟨row_eval row1 _ ?_, row_eval row2 _ ?_, row_eval row3 _ ?_⟩ <;>
    intro x <;> simp [value]

private def excess (a : ℕ) := (rowPolynomial (a+3)).eval (a : ℤ) - (count (a+3) a : ℤ)

private theorem excess_step (b : ℕ) :
    excess (b+2) = (count (b+3) (b+1) : ℤ) - count (b+3) b - excess b := by
  unfold excess
  rw [boundary_identity (b+2), show (↑(b+2 : ℕ) : ℤ)-1 = ↑(b+1 : ℕ) by omega,
    show (↑(b+2 : ℕ) : ℤ)-2 = ↑b by omega,
    ← count_eq_row (b+3) (b+1) (by omega), show b+2+1 = b+3 by omega]
  omega

private theorem bounds_excess (b : ℕ) :
    0 < excess (b+1) ∧ excess (b+1) ≤ (count (b+2) b : ℤ) := by
  induction b using Nat.twoStepInduction with
  | zero =>
    unfold excess
    rw [boundary_identity, first_rows.2.1]
    have h := row2 0 (by decide)
    norm_num [value] at h ⊢
    omega
  | one =>
    unfold excess
    rw [boundary_identity, first_rows.2.2]
    have h := row3 1 (by decide)
    norm_num [value] at h ⊢
    omega
  | more b ih _ =>
    rw [show b+2+1 = b+1+2 by omega, excess_step]
    have h : count (b+1+3) (b+1) + 2*count (b+2) b ≤ count (b+1+3) (b+1+1) :=
      Growth.two (b+2) b
    change _ ∧ _ ≤ (count (b+1+3) (b+1+1) : ℤ)
    omega

/-- For every n = a + 3, the row polynomial strictly overcounts at k = n − 3. -/
theorem sharp_cutoff (a : ℕ) :
    (count (a+3) a : ℤ) < (rowPolynomial (a+3)).eval (a : ℤ) := by
  apply sub_pos.mp
  cases a with
  | zero =>
    rw [boundary_identity, first_rows.1]
    norm_num
  | succ a => exact (bounds_excess a).1

end ConjectureLab.ShiftedArraysTable

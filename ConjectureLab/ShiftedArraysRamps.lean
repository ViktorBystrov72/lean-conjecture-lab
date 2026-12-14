module

public import ConjectureLab.ShiftedArraysRows
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-! # Two counters for the polynomial rows of A250351

At a cut we keep the number of open positions on the left and the
number of positions on the right reserved for earlier suffix labels.
One prefix and one suffix label are removed at each interior cut.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable.Ramps
open Finset
open scoped Classical

variable {n k v i b : ℕ} {s A F : Finset (Fin n)} {L : Finset ℕ}

private def hits (s : Finset (Fin n)) (v : ℕ) (w : Word n k) :=
  s.filter fun j => entry w j = v

private def eligible (s : Finset (Fin n)) (k v : ℕ) :=
  s.filter fun j => j.val ≤ v ∧ v ≤ j.val+k

private def words (k : ℕ) (s : Finset (Fin n)) (L : Finset ℕ) : Finset (Word n k) :=
  univ.filter fun w =>
    (∀ j ∉ s, w j = 0) ∧ (∀ j ∈ s, entry w j ∈ L) ∧ ∀ v, (hits s v w).card ≤ 2

private theorem mem_words {w : Word n k} : w ∈ words k s L ↔
    (∀ j ∉ s, w j = 0) ∧ (∀ j ∈ s, entry w j ∈ L) ∧ ∀ v, (hits s v w).card ≤ 2 := by
  simp only [words, mem_filter, mem_univ, true_and]

private theorem hits_sub (s : Finset (Fin n)) (v : ℕ) (w : Word n k) :
    hits s v w ⊆ eligible s k v := by
  intro j hj
  obtain ⟨hs, rfl⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hs, by have := (w j).isLt; unfold entry; omega⟩

private def clear (A : Finset (Fin n)) (w : Word n k) : Word n k :=
  fun j => if j ∈ A then 0 else w j

private def put (ha : A ⊆ eligible s k v) (w : Word n k) : Word n k := fun j =>
  if hj : j ∈ A then
    ⟨v - j.val, by have := (mem_filter.mp (ha hj)).2; omega⟩
  else w j

private theorem put_entry (ha : A ⊆ eligible s k v) (w : Word n k) (j : Fin n) :
    entry (put ha w) j = if j ∈ A then v else entry w j := by
  by_cases hj : j ∈ A
  · simp [entry, put, hj, Nat.add_sub_of_le (mem_filter.mp (ha hj)).2.1]
  · simp [entry, put, hj]

private theorem remove_value (hv : v ∉ L) (ha : A ⊆ eligible s k v) (hc : A.card ≤ 2) :
    ((words k s (insert v L)).filter (fun w => hits s v w = A)).card =
      (words k (s \ A) L).card := by
  have hs : A ⊆ s := ha.trans (filter_subset ..)
  refine card_bij' (fun w _ => clear A w) (fun w _ => put ha w) ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨hw1, rfl⟩ := mem_filter.mp hw
    obtain ⟨hp, hu, hm⟩ := mem_words.mp hw1
    refine mem_words.mpr ⟨?_, ?_, ?_⟩
    · intro j hj
      by_cases h : j ∈ hits s v w
      · simp [clear, h]
      · simp [clear, h, hp j (fun e => hj (mem_sdiff.mpr ⟨e,h⟩))]
    · intro j hj
      obtain ⟨hj, he⟩ := mem_sdiff.mp hj
      have hn : entry w j ≠ v := fun e => he (mem_filter.mpr ⟨hj,e⟩)
      have h : entry (clear (hits s v w) w) j = entry w j := by simp [entry, clear, he]
      rw [h]
      exact (mem_insert.mp (hu j hj)).resolve_left hn
    · intro u
      refine le_trans (card_le_card ?_) (hm u)
      intro j hj
      obtain ⟨hj, e⟩ := mem_filter.mp hj
      obtain ⟨hj, hn⟩ := mem_sdiff.mp hj
      exact mem_filter.mpr ⟨hj, by simpa [entry, clear, hn] using e⟩
  · intro w hw
    obtain ⟨hp, hu, hm⟩ := mem_words.mp hw
    have e : hits s v (put ha w) = A := by
      ext j
      rw [hits, mem_filter, put_entry]
      by_cases hj : j ∈ A
      · simp [hj, hs hj]
      · simp only [hj, ite_false, iff_false]
        rintro ⟨h, e⟩
        exact hv (e ▸ hu j (mem_sdiff.mpr ⟨h,hj⟩))
    refine mem_filter.mpr ⟨mem_words.mpr ⟨?_, ?_, ?_⟩, e⟩
    · intro j hj
      have h : j ∉ A := fun h => hj (hs h)
      simp [put, h, hp j (fun m => hj (mem_sdiff.mp m).1)]
    · intro j hj
      rw [put_entry]
      split
      · exact mem_insert_self ..
      next h => exact mem_insert_of_mem (hu j (mem_sdiff.mpr ⟨hj,h⟩))
    · intro u
      by_cases h : u = v
      · rwa [h, e]
      refine le_trans (card_le_card ?_) (hm u)
      intro j hj
      obtain ⟨hj, he⟩ := mem_filter.mp hj
      rw [put_entry] at he
      split at he
      · exact False.elim (h he.symm)
      next h' => exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hj,h'⟩,he⟩
  · intro w hw
    funext j
    by_cases h : j ∈ A
    · have e := (mem_filter.mp ((mem_filter.mp hw).2.symm ▸ h)).2
      apply Fin.ext
      simp only [put, dite_eq_left h]
      unfold entry at e
      omega
    · simp [put, clear, h]
  · intro w hw
    funext j
    by_cases h : j ∈ A
    · simp [clear, h, (mem_words.mp hw).1 j (by simp [h])]
    · simp [clear, put, h]

private def ways (k : ℕ) (s : Finset (Fin n)) (L : Finset ℕ) := (words k s L).card

private theorem insert_value (hv : v ∉ L) (s : Finset (Fin n)) (k : ℕ) :
    ways k s (insert v L) =
      ∑ p ∈ range 3, ∑ A ∈ (eligible s k v).powersetCard p, ways k (s \ A) L := by
  let f := hits s v (k := k)
  let U := (eligible s k v).powerset.filter (fun A => A.card ∈ range 3)
  have hm : ∀ w ∈ words k s (insert v L), f w ∈ U := by
    intro w hw
    have h := (mem_words.mp hw).2.2 v
    exact mem_filter.mpr ⟨mem_powerset.mpr (hits_sub s v w), mem_range.mpr (Nat.lt_succ_of_le h)⟩
  rw [ways, card_eq_sum_card_fiberwise hm]
  have ht : ∀ A ∈ U, ((words k s (insert v L)).filter (fun w => f w = A)).card =
      ways k (s \ A) L := by
    intro A hA
    obtain ⟨hs, ha⟩ := mem_filter.mp hA
    exact remove_value hv (mem_powerset.mp hs) (Nat.le_of_lt_succ (mem_range.mp ha))
  rw [sum_congr rfl ht]
  unfold U
  rw [sum_filter]
  simp_rw [powersetCard_eq_filter, sum_filter]
  rw [sum_comm]
  simp

private theorem all_words (n k : ℕ) : ways k (univ : Finset (Fin n)) (range (n+k)) =
    count n k := by
  rw [ways, count, Fintype.card_subtype]
  congr 1
  ext w
  have h (j : Fin n) : entry w j ∈ range (n+k) := by
    have := (w j).isLt
    rw [mem_range, entry]
    omega
  simp [h, hits, mem_words, valid_iff]

/-- Insert q new indistinguishable reservations into an ordered list of b.
For each union there are exactly (b+q choose q) choices of the new positions. -/
private theorem reservations (F : Finset (Fin n)) (b q : ℕ) (f : Finset (Fin n) → ℕ) :
    (∑ B ∈ F.powersetCard b, ∑ Q ∈ (F \ B).powersetCard q, f (B ∪ Q)) =
      (b+q).choose q * ∑ C ∈ F.powersetCard (b+q), f C := by
  have he : (b+q).choose q * ∑ C ∈ F.powersetCard (b+q), f C =
      ∑ C ∈ F.powersetCard (b+q), ∑ _ ∈ C.powersetCard q, f C := by
    rw [mul_sum]
    refine sum_congr rfl fun C h => ?_
    rw [sum_const, card_powersetCard, (mem_powersetCard.mp h).2, smul_eq_mul]
  rw [he, sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1 ∪ p.2, p.2⟩) (fun p _ => ⟨p.1 \ p.2, p.2⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨B,Q⟩ h
    obtain ⟨hB,hQ⟩ := mem_sigma.mp h
    obtain ⟨hb, eb⟩ := mem_powersetCard.mp hB
    obtain ⟨hq, eq⟩ := mem_powersetCard.mp hQ
    have hd : Disjoint B Q := disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp (hq h₂)).2 h₁
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr
      ⟨union_subset hb (hq.trans sdiff_subset), (card_union_of_disjoint hd).trans (by rw [eb,eq])⟩,
      mem_powersetCard.mpr ⟨subset_union_right,eq⟩⟩
  · rintro ⟨C,Q⟩ h
    obtain ⟨hC,hQ⟩ := mem_sigma.mp h
    obtain ⟨hc, ec⟩ := mem_powersetCard.mp hC
    obtain ⟨hq, eq⟩ := mem_powersetCard.mp hQ
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨sdiff_subset.trans hc, ?_⟩,
      mem_powersetCard.mpr ⟨?_,eq⟩⟩
    · rw [card_sdiff_of_subset hq, eq, ec, Nat.add_sub_cancel]
    · intro j hj
      exact mem_sdiff.mpr ⟨hc (hq hj), fun h' => (mem_sdiff.mp h').2 hj⟩
  · rintro ⟨B,Q⟩ h
    have hq := (mem_powersetCard.mp (mem_sigma.mp h).2).1
    have e : (B ∪ Q) \ Q = B := by
      ext i
      simp only [mem_sdiff, mem_union]
      have : i ∈ Q → i ∉ B := fun hi => (mem_sdiff.mp (hq hi)).2
      tauto
    change (⟨(B ∪ Q) \ Q, Q⟩ : Σ _ : Finset (Fin n), Finset (Fin n)) = _
    rw [e]
  · rintro ⟨C,Q⟩ h
    have hq := (mem_powersetCard.mp (mem_sigma.mp h).2).1
    change (⟨(C \ Q) ∪ Q, Q⟩ : Σ _ : Finset (Fin n), Finset (Fin n)) = _
    rw [sdiff_union_of_subset hq]

private def pending (k : ℕ) (A F : Finset (Fin n)) (L : Finset ℕ) (b : ℕ) :=
  ∑ B ∈ F.powersetCard b, ways k (A ∪ (F \ B)) L

private def future (n i : ℕ) := (univ : Finset (Fin n)).filter fun j => i ≤ j.val

private def remaining (n k i : ℕ) :=
  (range (n+k)).filter fun v => i ≤ v ∧ (v ≤ k ∨ k+1+i ≤ v)

private def residual (k i : ℕ) (A : Finset (Fin n)) (b : ℕ) :=
  pending k A (future n i) (remaining n k i) b

private def past (A : Finset (Fin n)) (i : ℕ) := ∀ j ∈ A, j.val < i

/-- Leave the next position open or consume the first reservation. -/
def position (f : ℕ → ℕ → ℕ) (a b : ℕ) :=
  f (a+1) b + if b = 0 then 0 else f a (b-1)

/-- At the cut use p copies of the expiring prefix value and reserve q
copies of the newly available suffix value. -/
def cut (f : ℕ → ℕ → ℕ) (a b : ℕ) :=
  ∑ p ∈ range 3, a.choose p *
    ∑ q ∈ range 3, (b+q).choose q * f (a-p) (b+q)

private theorem consume {x : Fin n} (hx : x ∉ F) (A : Finset (Fin n))
    (k b : ℕ) (L : Finset ℕ) :
    pending k A (insert x F) L b =
      pending k (insert x A) F L b + if b = 0 then 0 else pending k A F L (b-1) := by
  cases b with
  | zero => simp [pending, powersetCard_zero, union_insert]
  | succ b =>
    have hd : Disjoint (F.powersetCard (b+1)) ((F.powersetCard b).image (insert x)) := by
      refine disjoint_left.mpr fun _ hm hn => ?_
      obtain ⟨B,_,rfl⟩ := mem_image.mp hn
      exact hx ((mem_powersetCard.mp hm).1 (mem_insert_self ..))
    have hi : Set.InjOn (fun C : Finset (Fin n) => insert x C) (F.powersetCard b : Set (Finset (Fin n))) := by
      intro B hB C hC e
      have h₁ : x ∉ B := fun h => hx ((mem_powersetCard.mp hB).1 h)
      have h₂ : x ∉ C := fun h => hx ((mem_powersetCard.mp hC).1 h)
      simpa only [erase_insert h₁, erase_insert h₂] using congrArg (fun s => erase s x) e
    simp only [pending, powersetCard_succ_insert hx, sum_union hd, sum_image hi,
      Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    congr 1
    · refine sum_congr rfl fun B hB => ?_
      have h : x ∉ B := fun h => hx ((mem_powersetCard.mp hB).1 h)
      rw [insert_sdiff_of_notMem _ h, union_insert, insert_union]
    · refine sum_congr rfl fun B _ => ?_
      have e : insert x F \ insert x B = F \ B := by
        ext j
        by_cases h : j = x
        · simp [h, hx]
        simp [h]
      rw [e]

private theorem step_position (hi : i < n) (hA : past A i) (b k : ℕ) (f : ℕ → ℕ → ℕ)
    (h : ∀ (C : Finset (Fin n)), past C (i+1) → ∀ c,
      pending k C (future n (i+1)) (remaining n k i) c = f C.card c) :
    residual k i A b = position f A.card b := by
  let x : Fin n := ⟨i,hi⟩
  have hx : x ∉ future n (i+1) := by simp [x, future]
  have hf : future n i = insert x (future n (i+1)) := by
    ext j
    simp only [future, mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, x]
    omega
  have hy : x ∉ A := fun m => (Nat.lt_irrefl i) (hA x m)
  have ha : past A (i+1) := fun j m => Nat.lt_succ_of_lt (hA j m)
  have ha' : past (insert x A) (i+1) := by
    intro j hj
    rcases mem_insert.mp hj with rfl|m
    · exact Nat.lt_succ_self _
    exact ha j m
  simp only [residual, hf, consume hx, h _ ha', h _ ha, card_insert_of_notMem hy, position]

private theorem expose (hi : i+1 < n) (hk : n ≤ k+2) (hA : past A (i+1))
    (B : Finset (Fin n)) :
    ways k (A ∪ (future n (i+1) \ B)) (remaining n k i) =
      ∑ p ∈ range 3, ∑ P ∈ A.powersetCard p, ∑ q ∈ range 3,
        ∑ Q ∈ (future n (i+1) \ B).powersetCard q,
          ways k ((A \ P) ∪ (future n (i+1) \ (B ∪ Q))) (remaining n k (i+1)) := by
  have he : remaining n k i = insert i (insert (k+1+i) (remaining n k (i+1))) := by
    ext v
    simp only [remaining, mem_filter, mem_range, mem_insert]
    omega
  have hi' : i ∉ insert (k+1+i) (remaining n k (i+1)) := by
    simp only [remaining, mem_filter, mem_range, mem_insert]
    omega
  have hk' : k+1+i ∉ remaining n k (i+1) := by
    simp only [remaining, mem_filter, mem_range]
    omega
  have left : eligible (A ∪ (future n (i+1) \ B)) k i = A := by
    ext j
    by_cases h : j.val ≤ i
    · have h' : i ≤ j.val + k := by omega
      simp [eligible, future, h, h']
    have h' : j ∉ A := fun m => h (Nat.le_of_lt_succ (hA j m))
    simp [eligible, h, h']
  rw [he, insert_value hi', left]
  refine sum_congr rfl fun p _ => sum_congr rfl fun P hp => ?_
  have sub := (mem_powersetCard.mp hp).1
  have right : eligible ((A ∪ (future n (i+1) \ B)) \ P) k (k+1+i) =
      future n (i+1) \ B := by
    ext j
    by_cases h : i+1 ≤ j.val
    · have ha : j ∉ A := fun m => (Nat.not_le.mpr (hA j m)) h
      have hp' : j ∉ P := fun m => ha (sub m)
      simp [eligible, future, ha, hp', show j.val ≤ k+1+i by omega,
        show k+1+i ≤ j.val+k by omega]
    simp [eligible, future, show ¬i < j.val by omega, show ¬k+1+i ≤ j.val+k by omega]
  rw [insert_value hk', right]
  refine sum_congr rfl fun q _ => sum_congr rfl fun Q hq => ?_
  have hQ := (mem_powersetCard.mp hq).1
  congr 1
  ext j
  have hj : j ∈ A → j ∉ future n (i+1) := fun h hj =>
    (Nat.not_le.mpr (hA j h)) (mem_filter.mp hj).2
  have hm : j ∈ P → j ∈ A := @sub j
  have ht : j ∈ Q → j ∈ future n (i+1) := fun h => (mem_sdiff.mp (hQ h)).1
  simp only [mem_sdiff, mem_union]
  tauto

private theorem step_cut (hi : i+1 < n) (hk : n ≤ k+2) (hA : past A (i+1))
    (b : ℕ) (f : ℕ → ℕ → ℕ)
    (h : ∀ (C : Finset (Fin n)), past C (i+1) → ∀ c, residual k (i+1) C c = f C.card c) :
    pending k A (future n (i+1)) (remaining n k i) b = cut f A.card b := by
  unfold pending cut
  simp_rw [expose hi hk hA]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm, ← card_powersetCard (s := A), ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun P hp => ?_
  rw [sum_comm]
  have hP : past (A \ P) (i+1) := fun j hj => hA j (mem_sdiff.mp hj).1
  have hc : (A \ P).card = A.card - p := by
    rw [card_sdiff_of_subset (mem_powersetCard.mp hp).1, (mem_powersetCard.mp hp).2]
  refine sum_congr rfl fun q _ => ?_
  rw [← hc, ← h _ hP]
  exact reservations (future n (i+1)) b q (fun C =>
    ways k ((A \ P) ∪ (future n (i+1) \ C)) (remaining n k (i+1)))

/-- Assign a positions to t common labels, each of capacity two. -/
def common : ℕ → ℕ → ℕ
  | 0, a => if a = 0 then 1 else 0
  | t+1, a => ∑ p ∈ range 3, a.choose p * common t (a-p)

private theorem no_labels (k : ℕ) (s : Finset (Fin n)) :
    ways k s ∅ = if s.card = 0 then 1 else 0 := by
  by_cases hs : s = ∅
  · subst s
    have h : words k (∅ : Finset (Fin n)) ∅ = {fun _ => 0} := by
      ext w
      simp [mem_words, hits, funext_iff]
    simp [ways, h]
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hs
  have h : words k s ∅ = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact notMem_empty _ ((mem_words.mp hw).2.1 j hj)
  simp [ways, h, hs]

private theorem ways_common (k : ℕ) (s : Finset (Fin n)) (L : Finset ℕ)
    (hL : ∀ v ∈ L, ∀ j : Fin n, j.val ≤ v ∧ v ≤ j.val + k) :
    ways k s L = common L.card s.card := by
  induction L using Finset.induction_on generalizing s with
  | empty => exact no_labels k s
  | @insert v L hv ih =>
    have he : eligible s k v = s :=
      filter_true_of_mem fun j _ => hL v (mem_insert_self ..) j
    have h : ∀ u ∈ L, ∀ j : Fin n, j.val ≤ u ∧ u ≤ j.val + k :=
      fun u hu => hL u (mem_insert_of_mem hu)
    rw [card_insert_of_notMem hv, common, insert_value hv, he]
    refine sum_congr rfl fun p _ => ?_
    rw [← card_powersetCard (s := s), ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun P hp => ?_
    rw [ih _ h, card_sdiff_of_subset (mem_powersetCard.mp hp).1, (mem_powersetCard.mp hp).2]

private theorem finish (hi : i+1 = n) (hk : n ≤ k+2) (A : Finset (Fin n))
    (b : ℕ) : pending k A (future n (i+1)) (remaining n k i) b =
      if b = 0 then common (k+2-n) A.card else 0 := by
  have hf : future n (i+1) = ∅ := by
    ext j
    simp only [future, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    omega
  have hr : remaining n k i = Ico i (k+1) := by
    ext v
    simp only [remaining, mem_filter, mem_range, mem_Ico]
    omega
  have hh : ∀ v ∈ Ico i (k+1), ∀ j : Fin n, j.val ≤ v ∧ v ≤ j.val + k := by
    intro v hv j
    rw [mem_Ico] at hv
    omega
  rw [pending, hf, hr]
  cases b with
  | zero =>
    simp only [powersetCard_zero, sum_singleton, sdiff_empty, union_empty, ite_true]
    rw [ways_common k A _ hh, Nat.card_Ico, show k+1-i = k+2-n by omega]
  | succ b => simp

/-- Backwards evaluation of the two-counter recurrence. A terminal weight
h a is paid for a open positions, only if no reservation is left. -/
def run : ℕ → (ℕ → ℕ) → ℕ → ℕ → ℕ
  | 0, h, a, b => if b = 0 then h a else 0
  | 1, h, a, b => position (run 0 h) a b
  | r+2, h, a, b => position (cut (run (r+1) h)) a b

private theorem run_correct (r : ℕ) (hr : i + (r+1) = n) (hk : n ≤ k+2)
    (hA : past A i) (b : ℕ) :
    residual k i A b = run (r+1) (common (k+2-n)) A.card b := by
  induction r generalizing i A b with
  | zero =>
    rw [run]
    refine step_position (by omega) hA b k _ fun C _ c => ?_
    exact finish hr hk C c
  | succ r ih =>
    rw [run]
    refine step_position (by omega) hA b k _ fun C hC c => ?_
    exact step_cut (by omega) hk hC c _ (fun _ hD => ih (by omega) hD)

private theorem common_zero (t : ℕ) : common t 0 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [common, sum_range_succ, Nat.choose_zero_succ, ih]

/-- Correctness in the entire polynomial range, including zero common labels. -/
theorem count_run (n k : ℕ) (hk : n ≤ k+2) :
    count n k = run n (common (k+2-n)) 0 0 := by
  rw [← all_words]
  cases n with
  | zero =>
    rw [ways_common k _ _ (fun v _ j => Fin.elim0 j)]
    simp [run, common_zero]
  | succ n =>
    have he : future (n+1) 0 = univ := by simp [future]
    have hr : remaining (n+1) k 0 = range (n+1+k) := by
      ext v
      simp only [remaining, mem_filter, mem_range]
      omega
    have h := run_correct (i := 0) (A := ∅) n (by omega) hk (by simp [past]) 0
    simpa [residual, pending, he, hr, powersetCard_zero] using h

/-- Number of assignments using only the two ramps of labels with a
positions left open. All coefficients are independent of the width. -/
def boundary (n a : ℕ) := run n (fun j => if j = a then 1 else 0) 0 0

private def expands (n r : ℕ) (h : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ → ℕ → ℕ) :=
  ∀ a b, a+r ≤ n → f a b = ∑ j ∈ range (n+1), g j a b * h j

variable {r : ℕ} {h : ℕ → ℕ} {f : ℕ → ℕ → ℕ} {g : ℕ → ℕ → ℕ → ℕ}

private theorem position_expands (e : expands n r h f g) :
    expands n (r+1) h (position f) (fun j => position (g j)) := by
  intro a b ha
  simp only [position, add_mul, sum_add_distrib]
  rw [e (a+1) b (by omega)]
  by_cases hb : b = 0
  · simp [hb]
  simp only [hb, ite_false]
  rw [e a (b-1) (by omega)]

private theorem cut_expands (e : expands n r h f g) :
    expands n r h (cut f) (fun j => cut (g j)) := by
  intro a b ha
  simp only [cut, sum_mul, Nat.mul_assoc]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_sum, e (a-p) _ (by omega)]

private theorem run_expands (n r : ℕ) (h : ℕ → ℕ) :
    expands n r h (run r h) (fun j => run r (fun i => if i = j then 1 else 0)) := by
  induction r with
  | zero =>
    intro a b ha
    by_cases hb : b = 0
    · simp [run, hb, ite_mul, show a < n+1 by omega]
    simp [run, hb]
  | succ r ih =>
    cases r with
    | zero => exact position_expands ih
    | succ r => exact position_expands (cut_expands ih)

/-- The transfer needs only one width-independent set of boundary counts. -/
theorem count_boundary (n k : ℕ) (hk : n ≤ k+2) :
    count n k = ∑ a ∈ range (n+1), boundary n a * common (k+2-n) a := by
  rw [count_run n k hk]
  exact run_expands n n _ 0 0 (by omega)

/-- States with more reservations than remaining positions can be dropped. -/
theorem no_room (h : ℕ → ℕ) {r b : ℕ} (hb : r < b) (a : ℕ) : run r h a b = 0 := by
  induction r generalizing a b with
  | zero => simp [run, Nat.ne_of_gt hb]
  | succ r ih =>
    have ht : b ≠ 0 := by omega
    cases r with
    | zero => simp [run, position, ht, show b-1 ≠ 0 by omega]
    | succ r =>
      have hc (c j : ℕ) (hj : r+1 < j) : cut (run (r+1) h) c j = 0 := by
        refine sum_eq_zero fun p _ => ?_
        rw [sum_eq_zero (fun q _ => ?_), mul_zero]
        rw [ih (by omega), mul_zero]
      rw [run, position, ite_eq_right ht, hc _ _ (by omega), hc _ _ (by omega), add_zero]
end ConjectureLab.ShiftedArraysTable.Ramps

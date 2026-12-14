module

public import ConjectureLab.ShiftedArraysWeight
public import ConjectureLab.ShiftedArraysCommon
public import ConjectureLab.ShiftedArraysBinary

/-! # The first stable power of the A250351 transfer

On square-free coefficients, one deletion corresponds to multiplying by
the sum of the variables in the square-zero algebra. We work directly
with subsets so the identities apply over any field. The last section
combines the resulting witnesses with the change of width and the
binary kernel to obtain the sharp uniform bound in positive characteristic.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable
namespace RankIndex
open Finset Matrix
open scoped Classical

variable {F : Type*} [Field F] {n l d r : ℕ}

private abbrev Slots (n : ℕ) := Finset (Fin n)

private def del : ℕ → (Slots n → F) → Slots n → F
  | 0, f, s => f s
  | i+1, f, s => ∑ a ∈ s, del i f (s.erase a)

private theorem del_one (f : Slots n → F) {s : Slots n} (hs : s.card = d+1) :
    del 1 f s = ∑ t, if t ⊆ s ∧ t.card = d then f t else 0 := by
  rw [del, ← sum_filter]
  refine sum_bij (fun a _ => s.erase a) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    simp [erase_subset, card_erase_of_mem ha, hs]
  · intro a ha b hb h
    by_contra hn
    have : a ∈ s.erase b := mem_erase.mpr ⟨hn, ha⟩
    rw [← h] at this
    exact notMem_erase _ _ this
  · intro t ht
    obtain ⟨hts, ht'⟩ := (mem_filter.mp ht).2
    obtain ⟨a, ha, hn⟩ := exists_of_ssubset (show t ⊂ s from
      ⟨hts, fun e => by have := card_le_card e; omega⟩)
    refine ⟨a, ha, (eq_of_subset_of_card_le ?_ ?_).symm⟩
    · exact fun b hb => mem_erase.mpr ⟨by rintro rfl; exact hn hb, hts hb⟩
    · rw [card_erase_of_mem ha, hs, ht']; omega

private theorem del_map (e : Fin n ↪ Fin l) (j : ℕ) (f : Slots l → F) (s : Slots n) :
    del j f (s.map e) = del j (fun t => f (t.map e)) s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    rw [del, del, sum_map]
    exact sum_congr rfl fun a _ => by rw [← map_erase, ih]

private theorem del_insert (j : ℕ) (f : Slots n → F) {s : Slots n} {a : Fin n} (ha : a ∉ s) :
    del (j+1) f (insert a s) =
      del (j+1) (fun t => f (insert a t)) s + ((j : F)+1) * del j f s := by
  have edge (i : ℕ) {s : Slots n} (ha : a ∉ s) : del (i+1) f (insert a s) =
      del i f s + ∑ b ∈ s, del i f (insert a (s.erase b)) := by
    rw [del, sum_insert ha, erase_insert ha]
    congr 1
    exact sum_congr rfl fun b hb => by rw [erase_insert_of_ne (ne_of_mem_of_not_mem hb ha).symm]
  induction j generalizing s with
  | zero =>
    rw [edge 0 ha, Nat.cast_zero, zero_add (1 : F), one_mul, add_comm]
    rfl
  | succ j ih =>
    rw [edge _ ha]
    have e : (∑ b ∈ s, del (j+1) f (insert a (s.erase b))) =
        ∑ b ∈ s, (del (j+1) (fun t => f (insert a t)) (s.erase b) +
          ((j : F)+1) * del j f (s.erase b)) :=
      sum_congr rfl fun b _ => ih (fun h => ha (mem_of_mem_erase h))
    rw [e, sum_add_distrib, ← mul_sum, Nat.cast_succ, del, del]
    ring

private theorem del_add (j i : ℕ) (f : Slots n → F) (s : Slots n) :
    del j (del i f) s = del (i+j) f s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    change del (j+1) (del i f) s = del (i+j+1) f s
    rw [del, del]
    exact sum_congr rfl fun _ _ => ih _

private theorem del_neg (j : ℕ) (f : Slots n → F) (s : Slots n) :
    del j (fun t => -f t) s = -del j f s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih => simp only [del, ih, sum_neg_distrib]

private theorem del_congr {f g : Slots n → F} {j : ℕ} {s : Slots n} (hs : s.card = d+j)
    (h : ∀ t, t.card = d → f t = g t) : del j f s = del j g s := by
  induction j generalizing s with
  | zero => exact h s hs
  | succ j ih =>
    rw [del, del]
    exact sum_congr rfl fun a ha => ih (by rw [card_erase_of_mem ha, hs]; omega)

private theorem del_full {f : Slots n → F} (h : f ∅ = 1) {j : ℕ} {s : Slots n}
    (hs : s.card = j) : del j f s = (j.factorial : F) := by
  induction j generalizing s with
  | zero => rw [card_eq_zero.mp hs]; simpa [del] using h
  | succ j ih =>
    rw [del, sum_congr rfl (g := fun _ => (j.factorial : F)) (fun a ha => ih (by
      rw [card_erase_of_mem ha, hs, Nat.add_sub_cancel])), sum_const, nsmul_eq_mul, hs,
      Nat.factorial_succ, Nat.cast_mul]

/-! ## Rotation of the window -/

private def left (s : Slots n) : Slots (n+1) := insert 0 (s.map (Fin.succEmb n))
private def right (s : Slots n) : Slots (n+1) :=
  insert (Fin.last n) (s.map Fin.castSuccEmb)

private theorem no_zero (s : Slots n) : 0 ∉ s.map (Fin.succEmb n) := by simp [Fin.succEmb]
private theorem no_last (s : Slots n) : Fin.last n ∉ s.map Fin.castSuccEmb := by
  simp [Fin.castSucc_ne_last]

@[simp] private theorem card_left (s : Slots n) : (left s).card = s.card + 1 := by
  rw [left, card_insert_of_notMem (no_zero s), card_map]

@[simp] private theorem card_right (s : Slots n) : (right s).card = s.card + 1 := by
  rw [right, card_insert_of_notMem (no_last s), card_map]

private theorem rotate (s : Slots n) :
    (right s).map (Fin.succEmb (n+1)) = right (s.map (Fin.succEmb n)) := by
  unfold right
  rw [map_insert, Finset.map_map, Finset.map_map]
  rfl

private theorem commute (s : Slots n) : left (right s) = right (left s) := by
  rw [left, rotate]
  unfold right left
  rw [map_insert, insert_comm]
  rfl

private theorem left_sum (j : ℕ) (f : Slots (n+1) → F) (s : Slots n) :
    del (j+1) f (left s) = del (j+1) (fun t => f (left t)) s +
      ((j : F)+1) * del j f (s.map (Fin.succEmb n)) := by
  rw [left, del_insert j f (no_zero s), del_map]
  rfl

private theorem right_sum (j : ℕ) (f : Slots (n+1) → F) (s : Slots n) :
    del (j+1) f (right s) = del (j+1) (fun t => f (right t)) s +
      ((j : F)+1) * del j f (s.map Fin.castSuccEmb) := by
  rw [right, del_insert j f (no_last s), del_map]
  rfl

private def layer (p : State (n+2) → F) (i : ℕ) (s : Slots (n+1)) :=
  (p ᵥ* transferOver F (n+2) ^ i) (Stable.pendingHead s)

private def coeff (p : State (n+2) → F) (i : ℕ) (s : Slots n) := layer p i (left s)

private theorem pending {p : State (n+2) → F} (hp : p ᵥ* transferOver F (n+2) ^ r = 0)
    {i : ℕ} {s : Slots n} (hs : s.card = 2*i+1) :
    layer p i (s.map (Fin.succEmb n)) = -del 1 (coeff p i) s := by
  have h : del 1 (layer p i) (left s) = 0 := by
    rw [del_one _ (d := 2*i+1) (by rw [card_left, hs])]
    exact (Stable.kernel_layers hp i).1 _ (by rw [card_left, hs]) (mem_insert_self _ _)
  rw [left_sum 0, Nat.cast_zero, zero_add (1 : F), one_mul] at h
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)

private theorem filled {p : State (n+2) → F} (hp : p ᵥ* transferOver F (n+2) ^ r = 0)
    {i : ℕ} {s : Slots n} (hs : s.card = 2*i+2) :
    layer p (i+1) (right s) = del 2 (coeff p i) s := by
  have h : del 1 (layer p i) (s.map (Fin.succEmb n)) = -layer p (i+1) (right s) := by
    rw [del_one _ (d := 2*i+1) (by rw [card_map, hs])]
    exact (Stable.kernel_layers hp i).2 _ hs
  rw [del_map, del_congr (g := fun t => -del 1 (coeff p i) t) (d := 2*i+1) hs
    (fun _ ht => pending hp ht), del_neg, del_add] at h
  exact (neg_inj.mp h).symm

/-- Leading term with the new position filled. -/
private theorem incoming {p : State (n+3) → F} (hp : p ᵥ* transferOver F (n+3) ^ r = 0)
    {i : ℕ} {s : Slots n} (hs : s.card = 2*i+1) :
    coeff p (i+1) (right s) = del 2 (coeff p i) (left s) := by
  rw [coeff, commute]
  exact filled hp (by rw [card_left, hs])

/-- Leading term with the new position pending. -/
private theorem outgoing {p : State (n+3) → F} (hp : p ᵥ* transferOver F (n+3) ^ r = 0)
    {i : ℕ} {s : Slots n} (hs : s.card = 2*i+2) :
    coeff p (i+1) (s.map Fin.castSuccEmb) = -del 3 (coeff p i) (left s) := by
  have h := pending hp (i := i+1) (s := right s) (by rw [card_right, hs]; omega)
  rw [rotate, filled hp (i := i) (by rw [card_map, hs]), right_sum 0, Nat.cast_zero,
    zero_add (1 : F), one_mul] at h
  change del 2 _ _ = -(_ + coeff p (i+1) (s.map Fin.castSuccEmb)) at h
  have e : del 1 (fun t => coeff p (i+1) (right t)) s =
      del 1 (fun t => del 2 (coeff p i) (left t)) s :=
    del_congr (d := 2*i+1) hs (fun _ ht => incoming hp ht)
  rw [e] at h
  have h' := left_sum 0 (del 2 (coeff p i)) s
  rw [Nat.cast_zero, zero_add (1 : F), one_mul, del_add] at h'
  change del 3 (coeff p i) (left s) = _ + del 2 (coeff p i) (s.map (Fin.succEmb n)) at h'
  rw [h', h]
  ring

private theorem del_left (m j : ℕ) (f : Slots (n+1) → F) (s : Slots n) :
    del m (fun t => del j f (left t)) s = del (j+m) f (left s) -
      (m : F) * del (j+m-1) f (s.map (Fin.succEmb n)) := by
  cases m with
  | zero => simp [del]
  | succ m =>
    have h := left_sum m (del j f) s
    rw [del_add, del_add, ← Nat.cast_succ] at h
    rw [h, show j+(m+1)-1 = j+m by omega, show m+1 = m.succ from rfl, add_sub_cancel_right]

/-- Group the deletions according to whether they include the newest slot. -/
private theorem update {p : State (n+3) → F} (hp : p ᵥ* transferOver F (n+3) ^ r = 0)
    {i m : ℕ} {s : Slots n} (hs : s.card = 2*i+1+m) :
    del m (coeff p (i+1)) (right s) =
      (1 - (m : F)) * del (m+2) (coeff p i) (left s) +
      m * ((m : F)-2) * del (m+1) (coeff p i) (s.map (Fin.succEmb n)) := by
  cases m with
  | zero => simp only [Nat.cast_zero, sub_zero, one_mul, zero_mul, add_zero]; exact incoming hp hs
  | succ m =>
    rw [right_sum, del_map]
    have a : del (m+1) (fun t => coeff p (i+1) (right t)) s =
        del (m+1) (fun t => del 2 (coeff p i) (left t)) s :=
      del_congr (d := 2*i+1) hs (fun _ ht => incoming hp ht)
    have b : del m (fun t => coeff p (i+1) (t.map Fin.castSuccEmb)) s =
        del m (fun t => -del 3 (coeff p i) (left t)) s :=
      del_congr (d := 2*i+2) (by omega) (fun _ ht => outgoing hp ht)
    rw [a, b, del_neg, del_left, del_left, Nat.cast_succ,
      show 2+(m+1) = m+1+2 by omega, show 3+m = m+1+2 by omega,
      show m+1+2-1 = m+1+1 by omega]
    ring

/-! ## The coefficient containing all the new positions -/

private def Newest (i : ℕ) (s : Slots n) : Prop := ∀ a : Fin n, n ≤ a.val + i → a ∈ s

private theorem peel {s : Slots (n+1)} (hs : Fin.last n ∈ s) :
    ∃ t : Slots n, s = right t := by
  refine ⟨univ.filter (fun i : Fin n => i.castSucc ∈ s), ?_⟩
  ext i
  cases i using Fin.lastCases with
  | last => simp [right, hs]
  | cast j => simp [right, Fin.castSucc_ne_last]

private theorem shrink {s : Slots n} {i : ℕ} (hi : i ≤ n) (hs : Newest (i+1) (right s)) :
    Newest i (s.map (Fin.succEmb n)) := by
  intro a
  cases a using Fin.cases with
  | zero => simp; omega
  | succ j =>
    intro hj
    have h := hs j.castSucc (by simp at hj ⊢; omega)
    have : j ∈ s := by simpa [right, Fin.castSucc_ne_last] using h
    exact mem_map_of_mem (Fin.succEmb n) this

private theorem moment {p : State (n+3) → F} (hp : p ᵥ* transferOver F (n+3) ^ r = 0)
    (h₀ : p (Stable.pendingHead {0}) = 1) {i m : ℕ} {s : Slots (n+1)}
    (hs : s.card = 2*i+m) (hn : Newest i s) :
    del m (coeff p i) s = (weight i m : F) := by
  induction i generalizing s m with
  | zero =>
    rw [weight, Int.cast_natCast]
    exact del_full (by simpa [coeff, layer, left] using h₀) (by omega)
  | succ i ih =>
    obtain ⟨t, rfl⟩ := peel (hn (Fin.last n) (by simp))
    rw [card_right] at hs
    have ht : t.card ≤ n := by simpa using card_le_univ t
    have he := shrink (by omega) hn
    have hl : Newest i (left t) := fun a h => mem_insert_of_mem (he a h)
    rw [update hp (by omega), ih (m := m+2) (by rw [card_left]; omega) hl,
      ih (m := m+1) (by rw [card_map]; omega) he, weight]
    push_cast
    rfl

private theorem choose_slots {i : ℕ} (hi : 2*i ≤ n) :
    ∃ s : Slots n, s.card = 2*i ∧ Newest i s := by
  let e : Fin (2*i) ↪ Fin n :=
    ⟨fun a => ⟨n-2*i+a.val, by omega⟩, fun a b h =>
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  refine ⟨univ.map e, by simp, ?_⟩
  intro a ha
  refine mem_map.mpr ⟨⟨a.val-(n-2*i), by omega⟩, mem_univ _, Fin.ext ?_⟩
  change n-2*i+(a.val-(n-2*i)) = a.val
  omega

/-- A nonvanishing coefficient of the leading layer prevents stabilization. -/
private theorem witness (F : Type*) [Field F] {i : ℕ} (hi : 2*i ≤ n+1)
    (hw : (weight i 0 : F) ≠ 0) :
    ∃ p : State (n+3) → F, p ᵥ* transferOver F (n+3) ^ ((n+3)/2) = 0 ∧
      p ᵥ* transferOver F (n+3) ^ i ≠ 0 := by
  obtain ⟨p, hp, hu⟩ := Stable.kernel_unit F (k := n+1) (r := (n+3)/2) le_rfl
  obtain ⟨s, hs, hn⟩ := choose_slots hi
  refine ⟨p, hp, fun hz => hw ?_⟩
  rw [← moment hp hu (m := 0) hs hn, del, coeff, layer, hz]
  rfl

private theorem rank_drop {k i j : ℕ} (M : Matrix (State k) (State k) F) (hij : i ≤ j)
    {p : State k → F} (hp : p ᵥ* M ^ j = 0) (hn : p ᵥ* M ^ i ≠ 0) :
    (M ^ j).rank < (M ^ i).rank := by
  have h : LinearMap.ker (M ^ i).vecMulLinear < LinearMap.ker (M ^ j).vecMulLinear := by
    refine lt_of_le_not_ge ?_ (fun he => hn (he (show p ∈ LinearMap.ker (M ^ j).vecMulLinear
      from hp)))
    intro v hv
    change v ᵥ* M ^ i = 0 at hv
    change v ᵥ* M ^ j = 0
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [pow_add, ← vecMul_vecMul, hv, zero_vecMul]
  have lt := Submodule.finrank_lt_finrank_of_lt h
  have hi := LinearMap.finrank_range_add_finrank_ker (M ^ i).vecMulLinear
  have hj := LinearMap.finrank_range_add_finrank_ker (M ^ j).vecMulLinear
  rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row,
    ← range_vecMulLinear, ← range_vecMulLinear]
  omega

theorem rank_gt (F : Type*) [Field F] {k i : ℕ} (hi : 2*i+2 ≤ k)
    (hw : (weight i 0 : F) ≠ 0) :
    3 * 2^(k-2) < (transferOver F k ^ i).rank := by
  by_cases h : k = 2
  · subst k
    rw [show i = 0 by omega, pow_zero (transferOver F 2), rank_one, state_count]
    decide
  obtain ⟨n, rfl⟩ : ∃ n, k = n+3 := ⟨k-3, by omega⟩
  obtain ⟨p, hp, hn⟩ := witness F (n := n) (by omega) hw
  rw [← stable_rank F (k := n+3) (by omega) le_rfl]
  exact rank_drop _ (by omega) hp hn

end RankIndex

/-- The first stable power is exactly the integer part of half the width
over every field of characteristic zero. -/
theorem stable_rank_iff (F : Type*) [Field F] [CharZero F] {k r : ℕ} (hk : 2 ≤ k) :
    (transferOver F k ^ r).rank = 3 * 2^(k-2) ↔ k/2 ≤ r := by
  refine ⟨fun h => ?_, stable_rank F hk⟩
  by_contra hn
  exact (RankIndex.rank_gt F (k := k) (i := r) (by omega)
    (by exact_mod_cast RankIndex.weight_ne_zero r)).ne h.symm

theorem rank_before_three (F : Type*) [Field F] [CharP F 3] {k : ℕ} (hk : 4 ≤ k) :
    3 * 2^(k-2) < (transferOver F k).rank := by
  have e : RankIndex.weight 1 0 = ((2 : ℕ) : ℤ) := by decide
  simpa only [pow_one] using RankIndex.rank_gt F (k := k) (i := 1) hk
    (by rw [e, Int.cast_natCast, Ne, CharP.cast_eq_zero_iff F 3]; decide)

/-- For a fixed odd characteristic at least five, the rank is still
strictly larger than the stable rank at exponent `p-3` and width at least `2p-4`. -/
theorem rank_before_prime (F : Type*) [Field F] {p k : ℕ} [CharP F p]
    (hp : 5 ≤ p) (hk : 2*p-4 ≤ k) :
    3 * 2^(k-2) < (transferOver F k ^ (p-3)).rank :=
  RankIndex.rank_gt F (by omega) (RankIndex.weight_prime F hp)

/-! ## Sharp uniform bounds in positive characteristic -/

open Matrix

private theorem binary_first (k : ℕ) (hk : 2 ≤ k) (r : ℕ) (v : State k → Binary.F)
    (hv : v ᵥ* transferOver Binary.F k ^ (r+1) = 0) :
    v ᵥ* transferOver Binary.F k = 0 := by
  induction r generalizing v with
  | zero => simpa using hv
  | succ r ih =>
    rw [pow_succ', ← vecMul_vecMul] at hv
    exact Binary.kernel_step hk (by rw [sq, ← vecMul_vecMul]; exact ih _ hv)

/-- The binary calculation applies over every field of characteristic two. -/
theorem rank_char_two (F : Type*) [Field F] [CharP F 2] {k : ℕ} (hk : 2 ≤ k) :
    (transferOver F k).rank = 3 * 2^(k-2) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n+2 := ⟨k-2, by omega⟩
  rw [← pow_one (transferOver F (n+2)), Nat.add_sub_cancel]
  apply Stable.rank_of_basis
  intro w
  obtain ⟨v, hv, he⟩ := Stable.kernel_basis Binary.F (r := n+1) (by omega) w
  have hb := binary_first (n+2) hk n v hv
  let φ := ZMod.castHom (dvd_refl 2) F
  refine ⟨fun s => φ (v s), ?_, ?_⟩
  · rw [pow_one]
    funext s
    have h := congrArg φ (congrFun hb s)
    simpa [vecMul, dotProduct, transferOver] using h
  · intro u
    simp [he]

private theorem powers_antitone (F : Type*) [Field F] (k : ℕ) {i j : ℕ} (h : i ≤ j) :
    (transferOver F k ^ j).rank ≤ (transferOver F k ^ i).rank := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact rank_mul_le_left _ _

private theorem rank_later (F : Type*) [Field F] {i j k : ℕ} (hk : 2 ≤ k) (h : i ≤ j)
    (he : (transferOver F k ^ i).rank = 3 * 2^(k-2)) :
    (transferOver F k ^ j).rank = 3 * 2^(k-2) := by
  refine le_antisymm ((powers_antitone F k h).trans_eq he) ?_
  rw [← stable_rank F (r := j+k) hk (by omega)]
  exact powers_antitone F k (by omega)

theorem rank_char_odd (F : Type*) [Field F] {p k r : ℕ} [CharP F p] (hp : 3 ≤ p)
    (hk : 2 ≤ k) (hr : max 2 (p-2) ≤ r) :
    (transferOver F k ^ r).rank = 3 * 2^(k-2) := by
  have h₂ : (2 : F) ≠ 0 := by
    rw [show (2 : F) = ((2 : ℕ) : F) by simp, Ne, CharP.cast_eq_zero_iff F p]
    exact fun h => (show p ≤ 2 from Nat.le_of_dvd (by decide) h).not_gt hp
  have he : ((p-1 : ℕ) : F)+1 = 0 := by
    rw [← Nat.cast_succ, show (p-1).succ = p by omega]
    exact CharP.cast_eq_zero F p
  exact Common.rank F h₂ he (by omega) (by omega) hk

/-- First exponent which works simultaneously for every width. -/
def uniformExponent (p : ℕ) : ℕ := if p = 2 then 1 else max 2 (p-2)

theorem uniform_stable_rank (F : Type*) [Field F] {p k r : ℕ} [CharP F p]
    (hp : 2 ≤ p) (hk : 2 ≤ k) (hr : uniformExponent p ≤ r) :
    (transferOver F k ^ r).rank = 3 * 2^(k-2) := by
  by_cases h : p = 2
  · subst p
    apply rank_later F hk (i := 1) (by simpa [uniformExponent] using hr)
    rw [pow_one]
    exact rank_char_two F hk
  exact rank_char_odd F (p := p) (by omega) hk (by simpa [uniformExponent, h] using hr)

/-- At every sufficiently large width this bound is the first stable power.
The threshold is 2 in characteristic two, 4 in characteristic three, and
2p-4 in characteristic p at least five. -/
theorem uniform_stable_rank_iff (F : Type*) [Field F] {p k r : ℕ} [CharP F p]
    (hp : p.Prime) (hk : 2 * uniformExponent p ≤ k) :
    (transferOver F k ^ r).rank = 3 * 2^(k-2) ↔ uniformExponent p ≤ r := by
  have hlo := hp.two_le
  have hb : 2 ≤ k := by unfold uniformExponent at hk; split at hk <;> omega
  refine ⟨fun he => ?_, uniform_stable_rank F hlo hb⟩
  by_contra hn
  have strict : 3 * 2^(k-2) < (transferOver F k ^ (uniformExponent p-1)).rank := by
    by_cases h : p = 2
    · subst p
      exact RankIndex.rank_gt F (i := 0) hb (by simp [RankIndex.weight])
    by_cases h' : p = 3
    · subst p
      change 4 ≤ k at hk
      change _ < (transferOver F k ^ 1).rank
      rw [pow_one]
      exact rank_before_three F hk
    have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
    have h5 : 5 ≤ p := by omega
    rw [uniformExponent, ite_eq_right h, max_eq_right (by omega)] at hk ⊢
    rw [Nat.sub_sub]
    exact rank_before_prime F h5 (by omega)
  exact strict.not_ge ((powers_antitone F k (by omega : r ≤ uniformExponent p-1)).trans_eq he)

/-- The optimal simultaneous stabilization time in positive characteristic. -/
theorem uniform_exponent_iff (F : Type*) [Field F] {p r : ℕ} [CharP F p] (hp : p.Prime) :
    (∀ k, 2 ≤ k → (transferOver F k ^ r).rank = 3 * 2^(k-2)) ↔
      uniformExponent p ≤ r := by
  refine ⟨fun h => ?_, fun hr k hk => uniform_stable_rank F hp.two_le hk hr⟩
  apply (uniform_stable_rank_iff F hp (k := 2 * uniformExponent p) le_rfl).mp
  apply h
  unfold uniformExponent
  split <;> omega

end ConjectureLab.ShiftedArraysTable

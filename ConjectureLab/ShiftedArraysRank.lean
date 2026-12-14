module

public import ConjectureLab.ShiftedArraysTransfer
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Stable rank of the subset transfer for A250351

A coefficient has degree d if d positions other than the expiring one are
filled. In the generalized kernel this degree rises by at least two per
step. We prove injectivity on a quarter of the coordinates and then
surjectivity by a square system of equations for a finite path.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable
open Finset Matrix Module Window
open scoped Classical

/-- The same transfer as in `count_eq_transfer`, over an arbitrary field. -/
def transferOver (F : Type*) [Field F] (k : ℕ) : Matrix (State k) (State k) F :=
  (transfer k).map (Int.castRingHom F)

namespace Stable

variable {l k : ℕ} {F : Type*} [Field F]

private abbrev Slot (l : ℕ) := Finset (Fin l)
private abbrev V (F : Type*) (l : ℕ) := State (l+1) → F

/-- A set of filled positions represents its complementary string of pending bits. -/
private def bits (l : ℕ) : Slot l ≃ State l where
  toFun s i := decide (i ∉ s)
  invFun t := univ.filter (fun i => t i = false)
  left_inv s := by ext; simp
  right_inv t := by funext i; simp

private def front (b : Bool) (s : Slot l) : State (l+1) := prepend b (bits l s)
private def back (t : Slot l) (b : Bool) : State (l+1) := Fin.snoc (bits l t) b

private theorem front_cases (p : State (l+1)) : ∃ b s, p = front b s := by
  refine ⟨p 0, (bits l).symm (Fin.tail p), ?_⟩
  rw [front, Equiv.apply_symm_apply]
  exact (Fin.cons_self_tail p).symm

private theorem back_cases (p : State (l+1)) : ∃ t b, p = back t b := by
  refine ⟨(bits l).symm (Fin.init p), p (Fin.last l), ?_⟩
  rw [back, Equiv.apply_symm_apply]
  exact (Fin.snoc_init_self p).symm

@[simp] private theorem bits_apply (s : Slot l) (i : Fin l) : bits l s i = decide (i ∉ s) := rfl

private theorem pending_cast (t : Slot l) (b : Bool) (i : Fin l) :
    pending (back t b) i.val ↔ i ∉ t := by
  have h : pending (back t b) i.val ↔ back t b i.castSucc = true :=
    ⟨fun ⟨_, he⟩ => he, fun he => ⟨i.castSucc.isLt, he⟩⟩
  rw [h, back, Fin.snoc_castSucc, bits_apply, decide_eq_true_eq]

private theorem pending_last (t : Slot l) (b : Bool) : pending (back t b) l ↔ b = true := by
  have h : pending (back t b) l ↔ back t b (Fin.last l) = true :=
    ⟨fun ⟨_, he⟩ => he, fun he => ⟨(Fin.last l).isLt, he⟩⟩
  rw [h, back, Fin.snoc_last]

private theorem offered_cast (s : Slot l) (i : Fin l) : offered (bits l s) i.val ↔ i ∉ s := by
  rw [offered, or_iff_left i.isLt.ne]
  simp [pending, i.isLt]

private theorem subset_iff (s t : Slot l) (b : Bool) :
    (∀ i, pending (back t b) i → offered (bits l s) i) ↔ s ⊆ t := by
  constructor
  · intro h i hi
    by_contra hn
    exact (offered_cast s i).mp (h _ ((pending_cast t b i).mpr hn)) hi
  · intro h i hi
    by_cases he : i = l
    · exact Or.inr he
    have hi' : i < l := by obtain ⟨hl, _⟩ := hi; omega
    exact (offered_cast s ⟨i, hi'⟩).mpr
      (fun hs => (pending_cast t b ⟨i, hi'⟩).mp hi (h hs))

private def cost (b : Bool) : ℕ := if b then 0 else 1

private theorem total_back (s t : Slot l) (b : Bool) :
    total (l+1) (fun i => offered (bits l s) i ∧ ¬ pending (back t b) i) =
      (t \ s).card + cost b := by
  rw [total, sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  congr 1
  · have h (i : Fin l) : (offered (bits l s) i.val ∧ ¬ pending (back t b) i.val) ↔
        i ∈ t \ s := by simp [offered_cast, pending_cast, and_comm]
    simp [h]
    congr 1
    ext
    simp
  · cases b <;> simp [pending_last, offered, cost]

private theorem allowed_slots (s t : Slot l) (a b : Bool) :
    allowed (front a s) (back t b) ↔
      s ⊆ t ∧ t.card + cost b ≤ s.card + (if a then 1 else 2) := by
  rw [front, allowed_iff, fits, subset_iff, total_back]
  by_cases h : s ⊆ t
  · rw [card_sdiff_of_subset h, and_iff_right h, and_iff_right h]
    have := card_le_card h
    omega
  · simp [h]

private def mass (p : State l) : ℕ := ∑ i, cost (p i)

private theorem mass_bits (s : Slot l) : mass (bits l s) = s.card := by
  simp [mass, cost, ite_not]

private theorem mass_front (b : Bool) (s : Slot l) :
    mass (front b s) = cost b + s.card := by
  rw [mass, Fin.sum_univ_succ, ← mass_bits s]
  simp only [front, prepend, Fin.cons_zero, Fin.cons_succ, mass]

private theorem mass_back (s : Slot l) (b : Bool) :
    mass (back s b) = s.card + cost b := by
  rw [mass, Fin.sum_univ_castSucc, ← mass_bits s]
  simp only [back, Fin.snoc_last, Fin.snoc_castSucc, mass]

private theorem front_last (b : Bool) (s : Slot (k+1)) :
    front b s (Fin.last (k+1)) = decide (Fin.last k ∉ s) := by
  change prepend b (bits _ s) (Fin.last k).succ = _
  rw [prepend, Fin.cons_succ, bits_apply]

private theorem back_first (t : Slot (k+1)) (b : Bool) :
    back t b 0 = decide (0 ∉ t) := by
  change back t b (0 : Fin (k+1)).castSucc = _
  rw [back, Fin.snoc_castSucc, bits_apply]

private abbrev op (F : Type*) [Field F] (l : ℕ) : Module.End F (V F l) :=
  (transferOver F (l+1)).vecMulLinear

private def High (d : ℕ) (p : V F l) : Prop :=
  ∀ (s : Slot l), s.card < d → ∀ b, p (front b s) = 0

private theorem High.vanish {d : ℕ} {p : V F l} (hd : High d p) (t : State (l+1))
    (ht : mass t < d + cost (t 0)) : p t = 0 := by
  obtain ⟨b, s, rfl⟩ := front_cases t
  rw [mass_front, front, prepend, Fin.cons_zero] at ht
  exact hd s (by omega) b

private theorem High.at_back {d : ℕ} {p : V F l} (hd : High d p) (t : Slot l)
    (ht : t.card + 1 < d) (b : Bool) : p (back t b) = 0 := by
  apply hd.vanish
  rw [mass_back]
  have hb : cost b ≤ 1 := by cases b <;> decide
  omega

private def contribution (p : V F l) (t : Slot l) (b : Bool) (s : Slot l) : F :=
  (if s ⊆ t ∧ t.card + cost b ≤ s.card + 2 then p (front false s) else 0) +
  (if s ⊆ t ∧ t.card + cost b ≤ s.card + 1 then p (front true s) else 0)

private theorem next_eq (p : V F l) (t : Slot l) (b : Bool) :
    op F l p (back t b) = ∑ s, contribution p t b s := by
  rw [op, vecMulLinear_apply, vecMul, dotProduct, sum_states,
    ← Equiv.sum_comp (bits l), ← Equiv.sum_comp (bits l) (fun s =>
      p (prepend true s) * transferOver F (l+1) (prepend true s) (back t b)), ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  change p (front false s) * transferOver F _ (front false s) _ +
    p (front true s) * transferOver F _ (front true s) _ = _
  simp [transferOver, transfer, allowed_slots, contribution, mul_ite]

variable {d : ℕ}

private theorem High.low {p : V F l} (hd : High d p) (t : Slot l) (ht : t.card < d) (b : Bool) :
    op F l p (back t b) = 0 := by
  rw [next_eq]
  refine sum_eq_zero fun s _ => ?_
  by_cases h : s ⊆ t
  · simp [contribution, hd s (lt_of_le_of_lt (card_le_card h) ht)]
  · simp [contribution, h]

private theorem High.edge {p : V F l} (hd : High d p) (t : Slot l) (ht : t.card = d) (b : Bool) :
    op F l p (back t b) = p (front false t) + p (front true t) := by
  rw [next_eq, sum_eq_single_of_mem t (mem_univ _)]
  · cases b <;> simp [contribution, cost]
  · intro s _ hne
    by_cases h : s ⊆ t
    · have lt : s.card < d := by rw [← ht]; exact card_lt_card ⟨h, fun e => hne (Subset.antisymm h e)⟩
      simp [contribution, hd s lt]
    · simp [contribution, h]

/-- At the next degree the difference between leaving the new slot pending
and filling it counts exactly the ways to fill one old position. -/
private theorem High.diff {p : V F l} (hd : High d p) (t : Slot l) (ht : t.card = d+1) :
    op F l p (back t true) - op F l p (back t false) =
      ∑ s : Slot l, if s ⊆ t ∧ s.card = d then p (front true s) else 0 := by
  rw [next_eq, next_eq, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : s ⊆ t
  · have he := card_le_card h
    rcases lt_trichotomy s.card d with hl | hl | hl
    · simp [contribution, hd s hl, hl.ne]
    · simp [contribution, h, ht, hl, cost, Nat.add_assoc]
    · have hu : s.card = d+1 := by omega
      simp [contribution, h, ht, hu, cost]
  · simp [contribution, h]

private theorem High.extract {p : V F l} (hd : High d p) (s : Slot l) (hs : s.card = d) (i : Fin l)
    (hz : ∀ u : Slot l, u.card = d → i ∈ u → p (front true u) = 0) (hi : i ∉ s) :
    op F l p (back (insert i s) true) - op F l p (back (insert i s) false) = p (front true s) := by
  rw [hd.diff _ (by rw [card_insert_of_notMem hi, hs]), sum_eq_single_of_mem s (mem_univ _)]
  · simp [hs]
  · intro u _ hne
    split
    · rename_i h
      apply hz u h.2
      by_contra hnot
      have sub : u ⊆ s := fun j hj => (mem_insert.mp (h.1 hj)).resolve_left
        (by rintro rfl; exact hnot hj)
      exact hne (eq_of_subset_of_card_le sub (by omega))
    · rfl

/-! ## Degrees along a path ending at zero -/

private def Missing (d : ℕ) (p : V F (k+1)) (i : Fin (k+1)) : Prop :=
  ∀ s : Slot (k+1), s.card = d → i ∈ s → p (front true s) = 0

private def Detect (p : V F (k+1)) : Prop :=
  ∀ d, High d p → (Missing d p 0 ∨ Missing d p (Fin.last k)) → High (d+1) p

/-- If the successor has the detection property, its degree is at least
two higher. We inspect the last bit among the remaining positions. -/
private theorem jump {p : V F (k+1)} (h : Detect (op F _ p)) (hd : High d p) :
    High (d+2) (op F _ p) := by
  suffices ∀ i ≤ d+2, High i (op F _ p) from this _ le_rfl
  intro i
  induction i with
  | zero => exact fun _ s hs => by omega
  | succ i ih =>
    intro hi
    have hw := ih (by omega)
    apply h i hw
    right
    intro s hs hl
    obtain ⟨t, b, e⟩ := back_cases (front true s)
    have hb : b = false := by
      have he := congrFun e (Fin.last (k+1))
      simpa [front_last, hl, back] using he.symm
    subst b
    have he := congrArg mass e
    rw [mass_front, mass_back] at he
    simp only [cost, Bool.false_eq_true, ↓reduceIte] at he
    rw [e]
    by_cases ht : t.card < d
    · exact hd.low t ht false
    · have ht' : t.card = d := by omega
      rw [hd.edge t ht', ← hd.edge t ht' true]
      apply hw.vanish
      rw [mass_back, show cost true = 0 from rfl]
      omega

private theorem detect_step {p : V F (k+1)} (h : Detect (op F _ p)) : Detect p := by
  intro d hd hz
  have hw := jump h hd
  have vanish (t : Slot (k+1)) (ht : t.card = d+1) (h0 : 0 ∈ t) (b : Bool) :
      op F _ p (back t b) = 0 := by
    apply hw.vanish
    rw [mass_back, back_first, decide_eq_false (not_not.mpr h0)]
    have hb : cost b ≤ 1 := by cases b <;> decide
    rw [show cost false = 1 from rfl]
    omega
  have vanish_true (s : Slot (k+1)) (hs : s.card = d) : p (front true s) = 0 := by
    have aux (i : Fin (k+1)) (hm : Missing d p i) (hi : i ∉ s) (h0 : 0 ∈ insert i s) :
        p (front true s) = 0 := by
      have ht : (insert i s).card = d+1 := by rw [card_insert_of_notMem hi, hs]
      rw [← hd.extract s hs i hm hi, vanish _ ht h0, vanish _ ht h0, sub_zero]
    have first : Missing d p 0 := by
      rcases hz with h0 | hl
      · exact h0
      · intro t ht h0
        by_cases hi : Fin.last k ∈ t
        · exact hl t ht hi
        · have hc : (insert (Fin.last k) t).card = d+1 := by rw [card_insert_of_notMem hi, ht]
          have h0' : 0 ∈ insert (Fin.last k) t := mem_insert_of_mem h0
          rw [← hd.extract t ht _ hl hi, vanish _ hc h0', vanish _ hc h0', sub_zero]
    by_cases h0 : 0 ∈ s
    · exact first s hs h0
    · exact aux 0 first h0 (mem_insert_self _ _)
  intro s hs b
  by_cases hl : s.card < d
  · exact hd s hl b
  have he : s.card = d := by omega
  cases b
  · have hh := hw.at_back s (by omega) false
    rw [hd.edge s he, vanish_true s he, add_zero] at hh
    exact hh
  · exact vanish_true s he

private theorem detect_of_zero (r : ℕ) {p : V F (k+1)} (h : (op F _ ^ r) p = 0) :
    Detect p := by
  induction r generalizing p with
  | zero =>
    have he : p = 0 := by simpa using h
    subst p
    exact fun _ _ _ _ _ _ => rfl
  | succ r ih =>
    rw [pow_succ] at h
    exact detect_step (ih h)

/-- Record exactly the coefficients whose first bit is still pending
and whose second bit is filled. -/
private def pattern (w : State k) : State (k+2) := prepend true (prepend false w)

private def suffix (s : Slot (k+1)) : State k := Fin.tail (bits (k+1) s)

private theorem front_pattern (s : Slot (k+1)) (hs : 0 ∈ s) :
    front true s = pattern (suffix s) := by
  have e : bits _ s 0 = false := by simp [hs]
  unfold front pattern suffix
  rw [← e]
  exact congrArg (prepend true) (Fin.cons_self_tail _).symm

private theorem zero_of_pattern {p : V F (k+1)} {r : ℕ} (hr : (op F _ ^ r) p = 0)
    (hz : ∀ w, p (pattern w) = 0) : p = 0 := by
  have hall (i : ℕ) : High i p := by
    induction i with
    | zero => exact fun _ h => by omega
    | succ i ih =>
      apply detect_of_zero _ hr _ ih
      left
      intro s _ hs
      rw [front_pattern s hs, hz]
  funext w
  obtain ⟨b, s, rfl⟩ := front_cases w
  exact hall (s.card+1) s (by omega) b

/-- Every suffix occurs on an odd layer. Toggle the first position to
choose the parity without affecting the suffix. -/
private theorem odd_layer (w : State k) :
    ∃ s : Slot (k+1), s.card % 2 = 1 ∧ suffix s = w := by
  let t := ((bits _).symm (prepend true w))
  have ht : bits _ t = prepend true w := Equiv.apply_symm_apply _ _
  have h₀ : 0 ∉ t := by
    have e := congrFun ht 0
    simpa [prepend] using e
  have hs : suffix t = w := by
    unfold suffix
    rw [ht, prepend, Fin.tail_cons]
  by_cases h : t.card % 2 = 1
  · exact ⟨t, h, hs⟩
  refine ⟨insert 0 t, by rw [card_insert_of_notMem h₀]; omega, ?_⟩
  rw [← hs]
  funext i
  change bits _ (insert 0 t) i.succ = bits _ t i.succ
  simp

/-! ## A square system for a path of length r

At time t both halves have degree at least d = 2t+1. Below d we impose
these zero coordinates. Above d we impose the transfer equation. At d the
two output coordinates agree. The spare equation prescribes a coordinate
of the initial vector. Every prescribed coordinate occurs on an odd layer.
-/

private abbrev Path (F : Type*) (k r : ℕ) := Fin (r+1) → V F (k+1)
variable {r : ℕ}

private def equation (P : Path F k r) (i : Fin (r+1)) (s : Slot (k+1)) (b : Bool) : F :=
  if hi : i.val < r then
    if s.card < 2*i.val+1 then P i (front b s)
    else if s.card = 2*i.val+1 ∧ b = true then P 0 (pattern (suffix s))
    else op F _ (P i) (back s b) - P ⟨i.val+1, by omega⟩ (back s b)
  else P i (front b s)

private def system (F : Type*) [Field F] (k r : ℕ) : Module.End F (Path F k r) where
  toFun P i w := equation P i ((bits _).symm (Fin.tail w)) (w 0)
  map_add' P Q := by
    funext i w
    simp only [equation, Pi.add_apply]
    split_ifs <;> simp [map_add, add_sub_add_comm]
  map_smul' c P := by
    funext i w
    simp only [equation, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [map_smul, mul_sub]

private def target (r : ℕ) (z : State k → F) : Path F k r := fun i w =>
  let s := (bits _).symm (Fin.tail w)
  if i.val < r ∧ s.card = 2*i.val+1 ∧ w 0 = true then z (suffix s) else 0

private theorem equation_eq {P : Path F k r} {z : State k → F}
    (e : system F k r P = target r z) (i : Fin (r+1)) (s : Slot (k+1)) (b : Bool) :
    equation P i s b =
      if i.val < r ∧ s.card = 2*i.val+1 ∧ b = true then z (suffix s) else 0 := by
  simpa [system, target, front, prepend] using congrFun (congrFun e i) (front b s)

private theorem final_zero {P : Path F k r} {z : State k → F}
    (e : system F k r P = target r z) : P (Fin.last r) = 0 := by
  funext w
  obtain ⟨b, s, rfl⟩ := front_cases w
  simpa [equation] using equation_eq e (Fin.last r) s b

private theorem path_high {P : Path F k r} {z : State k → F}
    (e : system F k r P = target r z) (i : Fin (r+1)) : High (2*i.val+1) (P i) := by
  intro s hs b
  have h := equation_eq e i s b
  by_cases hi : i.val < r <;> simpa [equation, hi, hs, hs.ne] using h

private theorem path_step {P : Path F k r} {z : State k → F}
    (e : system F k r P = target r z) (i : Fin r) :
    op F _ (P i.castSucc) = P i.succ := by
  funext w
  obtain ⟨s, b, rfl⟩ := back_cases w
  have ha := path_high e i.castSucc
  have hb := path_high e i.succ
  change High (2*i.val+1) (P i.castSucc) at ha
  change High (2*(i.val+1)+1) (P i.succ) at hb
  have h (c : Bool) (hs : 2*i.val+1 ≤ s.card) (hc : ¬ (s.card = 2*i.val+1 ∧ c = true)) :
      op F _ (P i.castSucc) (back s c) = P i.succ (back s c) := by
    have hh := equation_eq e i.castSucc s c
    simp [equation, i.isLt, not_lt.mpr hs, hc, sub_eq_zero] at hh
    exact hh
  rcases lt_trichotomy s.card (2*i.val+1) with hl | he | hg
  · rw [ha.low s hl, hb.at_back s (by omega)]
  · cases b
    · exact h false he.ge (by simp)
    · rw [ha.edge s he, ← ha.edge s he false, h false he.ge (by simp),
        hb.at_back s (by omega), hb.at_back s (by omega)]
  · exact h b hg.le (fun hh => hg.ne' hh.1)

private theorem path_power {P : Path F k r} {z : State k → F}
    (e : system F k r P = target r z) (i : Fin (r+1)) :
    P i = (op F _ ^ i.val) (P 0) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← path_step e i, ih, Fin.val_succ, pow_succ']
    rfl

private theorem prescribed {P : Path F k r} {z : State k → F}
    (e : system F k r P = target r z) (hr : (k+2)/2 ≤ r) (w : State k) :
    P 0 (pattern w) = z w := by
  obtain ⟨s, hm, rfl⟩ := odd_layer w
  have hs : s.card ≤ k+1 := by simpa using card_le_univ s
  let i : Fin (r+1) := ⟨s.card/2, by omega⟩
  have hi : i.val < r := by dsimp [i]; omega
  have he : s.card = 2*i.val+1 := by dsimp [i]; omega
  simpa [equation, hi, he] using equation_eq e i s true

private theorem system_injective (F : Type*) [Field F] (hr : (k+2)/2 ≤ r) :
    Function.Injective (system F k r) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro P h
  have e : system F k r P = target r (0 : State k → F) := by
    rw [h]
    funext i w
    simp [target]
  have hk : (op F _ ^ r) (P 0) = 0 :=
    (path_power e (Fin.last r)).symm.trans (final_zero e)
  have hz := zero_of_pattern hk (prescribed e hr)
  funext i
  rw [path_power e i, hz, map_zero]
  rfl

private def projection (F : Type*) [Field F] (k r : ℕ) :
    LinearMap.ker (op F (k+1) ^ r) →ₗ[F] (State k → F) where
  toFun p w := p.val (pattern w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem projection_bijective (F : Type*) [Field F] (hr : (k+2)/2 ≤ r) :
    Function.Bijective (projection F k r) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    apply Subtype.ext
    exact zero_of_pattern (LinearMap.mem_ker.mp p.property) (congrFun hp)
  · intro z
    obtain ⟨P, h⟩ := LinearMap.injective_iff_surjective.mp (system_injective F hr) (target r z)
    have hk : (op F _ ^ r) (P 0) = 0 :=
      (path_power h (Fin.last r)).symm.trans (final_zero h)
    exact ⟨⟨P 0, LinearMap.mem_ker.mpr hk⟩, funext (prescribed h hr)⟩

private theorem op_pow (F : Type*) [Field F] (l r : ℕ) :
    op F l ^ r = (transferOver F (l+1) ^ r).vecMulLinear := by
  induction r with
  | zero =>
    ext v s
    simp
  | succ r ih =>
    rw [pow_succ', pow_succ (transferOver _ _), ih]
    apply LinearMap.ext
    intro v
    exact vecMul_vecMul v (transferOver F (l+1) ^ r) (transferOver F (l+1))

/-- A vector in the kernel of a power is determined by its coordinates
with the first position vacant and the second filled. -/
theorem kernel_detection {v : State (k+2) → F}
    (hv : v ᵥ* transferOver F (k+2) ^ r = 0)
    (hz : ∀ w : State k, v (prepend true (prepend false w)) = 0) : v = 0 := by
  apply zero_of_pattern (r := r) _ hz
  rw [op_pow]
  exact hv

/-- Remove all coordinates with the first position vacant and the second
filled, without changing the image under the stabilized transfer. -/
theorem remove_pattern (F : Type*) [Field F] (hr : (k+2)/2 ≤ r)
    (v : State (k+2) → F) :
    ∃ u : State (k+2) → F, (∀ w : State k, u (prepend true (prepend false w)) = 0) ∧
      u ᵥ* transferOver F (k+2) ^ r = v ᵥ* transferOver F (k+2) ^ r := by
  obtain ⟨p, hp⟩ := (projection_bijective F hr).surjective (fun w => v (pattern w))
  have he := (congrArg (fun f : Module.End F (V F (k+1)) => f p.val)
    (op_pow F (k+1) r).symm).trans (LinearMap.mem_ker.mp p.property)
  change p.val ᵥ* transferOver F (k+2) ^ r = 0 at he
  refine ⟨v-p.val, fun w => sub_eq_zero.mpr (congrFun hp w).symm, ?_⟩
  rw [sub_vecMul, he, sub_zero]

private theorem finrank_of_bijective (F : Type*) [Field F]
    (bij : Function.Bijective (projection F k r)) :
    finrank F (LinearMap.range (transferOver F (k+2) ^ r).vecMulLinear) = 3 * 2^k := by
  rw [← op_pow]
  have hker := (LinearEquiv.ofBijective _ bij).finrank_eq
  rw [Module.finrank_pi, state_count] at hker
  have h := LinearMap.finrank_range_add_finrank_ker (op F (k+1) ^ r)
  rw [hker] at h
  have hs : finrank F (V F (k+1)) = 2^k * 4 := by
    unfold V
    rw [Module.finrank_pi, state_count, pow_succ, pow_succ, Nat.mul_assoc]
  rw [hs] at h
  exact Nat.add_right_cancel (h.trans (show 2^k * 4 = 3 * 2^k + 2^k by omega))

theorem finrank_range (F : Type*) [Field F] (hr : (k+2)/2 ≤ r) :
    finrank F (LinearMap.range (transferOver F (k+2) ^ r).vecMulLinear) = 3 * 2^k :=
  finrank_of_bijective F (projection_bijective F hr)

/-- At a stable power the kernel realizes any assignment on the distinguished
coordinates. In particular it contains a lift of each coordinate vector. -/
theorem kernel_basis (F : Type*) [Field F] (hr : (k+2)/2 ≤ r) (w : State k) :
    ∃ p : State (k+2) → F, p ᵥ* transferOver F (k+2) ^ r = 0 ∧
      ∀ v, p (prepend true (prepend false v)) = if v = w then 1 else 0 := by
  obtain ⟨p, hp⟩ := (projection_bijective F hr).surjective (fun v => if v = w then 1 else 0)
  exact ⟨p.val, (congrArg (fun f : Module.End F (V F (k+1)) => f p.val)
    (op_pow F (k+1) r).symm).trans (LinearMap.mem_ker.mp p.property), congrFun hp⟩

/-- A family of kernel vectors realizing all the coordinate vectors
certifies stabilization, including at earlier powers in positive characteristic. -/
theorem rank_of_basis (F : Type*) [Field F]
    (hb : ∀ w : State k, ∃ p : State (k+2) → F, p ᵥ* transferOver F (k+2) ^ r = 0 ∧
      ∀ v, p (prepend true (prepend false v)) = if v = w then 1 else 0) :
    (transferOver F (k+2) ^ r).rank = 3 * 2^k := by
  have bij : Function.Bijective (projection F k r) := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro p hp
      apply Subtype.ext
      exact zero_of_pattern (LinearMap.mem_ker.mp p.property) (congrFun hp)
    · choose p hp he using hb
      have h (w) : p w ∈ LinearMap.ker (op F (k+1) ^ r) := by
        rw [LinearMap.mem_ker, op_pow]
        exact hp w
      intro z
      refine ⟨∑ w, z w • (⟨p w, h w⟩ : LinearMap.ker (op F (k+1) ^ r)), ?_⟩
      funext v
      simp only [map_sum, map_smul, projection, LinearMap.coe_mk,
        AddHom.coe_mk, pattern, he]
      simp
  rw [Matrix.rank_eq_finrank_span_row, ← range_vecMulLinear]
  exact finrank_of_bijective F bij

/-! ## The first possible nonzero layer of a kernel vector -/

/-- The state with the first position pending and precisely `s` filled in the tail. -/
def pendingHead (s : Finset (Fin l)) : State (l+1) :=
  prepend true (fun i => decide (i ∉ s))

private theorem rotated (s : Slot k) :
    back (s.map (Fin.succEmb k)) false =
      pendingHead (insert (Fin.last k) (s.map Fin.castSuccEmb)) := by
  change back _ false = front true (insert (Fin.last k) (s.map Fin.castSuccEmb))
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [back_first]
    simp [front, prepend, Fin.succEmb]
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      change back _ _ (Fin.last (k+1)) = _
      rw [back, Fin.snoc_last]
      simp [front, prepend]
    | cast i =>
      rw [Fin.succ_castSucc, back, Fin.snoc_castSucc]
      rw [← Fin.succ_castSucc]
      simp [front, prepend, Fin.succEmb, Fin.castSucc_ne_last]

theorem kernel_unit (F : Type*) [Field F] (hr : (k+2)/2 ≤ r) :
    ∃ p : State (k+2) → F, p ᵥ* transferOver F (k+2) ^ r = 0 ∧
      p (pendingHead {0}) = 1 := by
  obtain ⟨p, hp⟩ := (projection_bijective F hr).surjective (fun _ => 1)
  refine ⟨p.val, ?_, ?_⟩
  · exact (congrArg (fun f : Module.End F (V F (k+1)) => f p.val)
      (op_pow F (k+1) r).symm).trans (LinearMap.mem_ker.mp p.property)
  · change p.val (front true {0}) = 1
    rw [front_pattern _ (mem_singleton_self _)]
    exact congrFun hp _

/-- On a path to zero, the first possible degree at time `i` is `2*i+1`.
Summing the coefficients one layer below `t` yields zero when the first
slot of `t` is filled, and the negative of the next coefficient otherwise. -/
theorem kernel_layers {p : State (k+2) → F}
    (hp : p ᵥ* transferOver F (k+2) ^ r = 0) (i : ℕ) :
    let c := fun j s => (p ᵥ* transferOver F (k+2) ^ (j : ℕ)) (pendingHead s)
    (∀ t : Finset (Fin (k+1)), t.card = 2*i+2 → 0 ∈ t →
      (∑ s, if s ⊆ t ∧ s.card = 2*i+1 then c i s else 0) = 0) ∧
    (∀ t : Finset (Fin k), t.card = 2*i+2 →
      (∑ s, if s ⊆ t.map (Fin.succEmb k) ∧ s.card = 2*i+1 then c i s else 0) =
        -c (i+1) (insert (Fin.last k) (t.map Fin.castSuccEmb))) := by
  have hk : (op F _ ^ r) p = 0 := by rw [op_pow]; exact hp
  have det (j : ℕ) : Detect ((op F _ ^ j) p) := by
    apply detect_of_zero r
    rw [← mul_apply_eq_comp, ← pow_add, Nat.add_comm r j, pow_add, mul_apply_eq_comp,
      hk, map_zero]
  have hi (j : ℕ) : High (2*j+1) ((op F _ ^ j) p) := by
    induction j with
    | zero =>
      apply det 0 0 (fun _ h => by omega)
      left
      intro s hs h
      have := card_pos.mpr (show s.Nonempty from ⟨0, h⟩)
      omega
    | succ j ih =>
      have hd := det (j+1)
      rw [pow_succ', mul_apply_eq_comp] at hd
      rw [pow_succ', mul_apply_eq_comp, show 2*(j+1)+1 = 2*j+1+2 by omega]
      exact jump hd ih
  have next := hi (i+1)
  have eq (t : Slot (k+1)) (ht : t.card = 2*i+2) :
      (∑ s, if s ⊆ t ∧ s.card = 2*i+1 then
        (p ᵥ* transferOver F (k+2) ^ i) (pendingHead s) else 0) =
          -((op F _ ^ (i+1)) p) (back t false) := by
    have h := (hi i).diff t ht
    rw [← mul_apply_eq_comp, ← pow_succ'] at h
    have hz : ((op F _ ^ (i+1)) p) (back t true) = 0 := by
      apply next.vanish
      rw [mass_back, show cost true = 0 from rfl]
      omega
    rw [hz, zero_sub, op_pow F _ i] at h
    exact h.symm
  constructor
  · intro t ht h₀
    rw [eq t ht, next.vanish, neg_zero]
    rw [mass_back, back_first, decide_eq_false (not_not.mpr h₀)]
    omega
  · intro t ht
    rw [eq _ (by simpa using ht), rotated, op_pow]
    rfl

end Stable

/-- Stable rank in every characteristic, with the exponent valid from
the integer part of half the width. -/
theorem stable_rank (F : Type*) [Field F] {k r : ℕ} (hk : 2 ≤ k) (hr : k/2 ≤ r) :
    (transferOver F k ^ r).rank = 3 * 2^(k-2) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m+2 := ⟨k-2, by omega⟩
  rw [Matrix.rank_eq_finrank_span_row, ← range_vecMulLinear, Nat.add_sub_cancel]
  exact Stable.finrank_range F hr

end ConjectureLab.ShiftedArraysTable

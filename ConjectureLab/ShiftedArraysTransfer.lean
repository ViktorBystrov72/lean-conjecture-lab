module

public import ConjectureLab.ShiftedArraysRows
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # OEIS A250351: transfer by values

At each step we assign the least available value. A bit records a position
still waiting for a value, so the states here are the complements of the
filled subsets in the paper. A schedule stores one plus the time of service,
with zero reserved for inactive positions.
-/

@[expose] public section
noncomputable section
namespace ConjectureLab.ShiftedArraysTable
open Finset
open scoped Classical

abbrev State (k : ℕ) := Fin k → Bool

variable {k n : ℕ} {s t : State k}

theorem state_count (k : ℕ) : Fintype.card (State k) = 2^k := by
  simp [State]

def pending (s : State k) (i : ℕ) : Prop := ∃ h : i < k, s ⟨i, h⟩ = true

/-- The window and all n positions still to arrive. -/
def needed (n : ℕ) (s : State k) (i : ℕ) : Prop :=
  pending s i ∨ (k ≤ i ∧ i < k + n)

def offered (s : State k) (i : ℕ) : Prop := pending s i ∨ i = k

def served (s t : State k) (i : ℕ) : Prop :=
  offered s i ∧ ¬ (i ≠ 0 ∧ pending t (i-1))

def capacity (p : ℕ → Prop) : Prop :=
  ∀ i j l, i < j → j < l → p i → p j → p l → False

/-- A pending bit must have come from an available position. Position
zero expires, and at most two positions can be served in the step. -/
def allowed (s t : State k) : Prop :=
  (∀ j, pending t j → offered s (j+1)) ∧ capacity (served s t)

structure Schedule (n : ℕ) (s : State k) where
  time : ℕ → ℕ
  live : ∀ i, time i ≠ 0 ↔ needed n s i
  deadline : ∀ i, time i ≤ i+1
  release : ∀ i, time i ≠ 0 → i+1 ≤ time i + k
  limit : ∀ v, v ≠ 0 → capacity (fun i => time i = v)

namespace Schedule

@[ext] theorem ext {a b : Schedule n s} (h : ∀ i, a.time i = b.time i) : a = b := by
  cases a
  cases b
  congr
  exact funext h

theorem support (a : Schedule n s) {i : ℕ} (h : a.time i ≠ 0) : i < k + n := by
  rcases (a.live i).mp h with ⟨hi, _⟩ | ⟨_, hi⟩ <;> omega

def encode (a : Schedule n s) : Fin (k+n) → Fin (k+n+1) :=
  fun i => ⟨a.time i.val, by have := a.deadline i.val; omega⟩

instance (n : ℕ) (s : State k) : Fintype (Schedule n s) := by
  refine Fintype.ofInjective encode ?_
  intro a b h
  apply ext
  intro i
  by_cases hi : i < k+n
  · exact congrArg Fin.val (congrFun h ⟨i, hi⟩)
  · have ha : a.time i = 0 := by by_contra h; exact hi (a.support h)
    have hb : b.time i = 0 := by by_contra h; exact hi (b.support h)
    exact ha.trans hb.symm

/-- State after serving the first value. -/
def next (a : Schedule (n+1) s) : State k :=
  fun j => decide (1 < a.time (j.val + 1))

theorem next_pending (a : Schedule (n+1) s) (i : ℕ) :
    pending a.next i ↔ i < k ∧ 1 < a.time (i+1) := by
  simp [pending, next]

private theorem now (s : State k) {i : ℕ} (hi : i ≤ k) :
    needed (n+1) s i ↔ offered s i := by
  unfold needed offered
  exact or_congr Iff.rfl (by omega)

theorem serves (a : Schedule (n+1) s) (i : ℕ) :
    served s a.next i ↔ a.time i = 1 := by
  unfold served
  rw [next_pending]
  by_cases h : i ≤ k
  · rw [← (a.live i).trans (now s h)]
    have h2 := a.deadline i
    cases i with
    | zero => omega
    | succ i => rw [Nat.succ_sub_one]; omega
  · have h1 : ¬ offered s i := by
      rintro (⟨h', _⟩ | h') <;> omega
    have h2 := a.release i
    simp only [h1, false_and, false_iff]
    omega

theorem legal (a : Schedule (n+1) s) : allowed s a.next := by
  constructor
  · intro j hj
    obtain ⟨hj, h⟩ := (a.next_pending j).mp hj
    exact ((a.live (j+1)).trans (now s (by omega))).mp (by omega)
  · unfold capacity
    simp_rw [a.serves]
    exact a.limit 1 (by decide)

def drop (a : Schedule (n+1) s) : Schedule n a.next where
  time i := a.time (i+1) - 1
  live i := by
    rw [needed, next_pending]
    by_cases h : i < k
    · omega
    · have hl := a.live (i+1)
      have hr := a.release (i+1)
      have h' : ¬pending s (i+1) := by rintro ⟨hi, _⟩; omega
      simp only [needed, h', false_or] at hl
      omega
  deadline i := by have := a.deadline (i+1); omega
  release i hi := by have := a.release (i+1); omega
  limit v hv i j l hij hjl hi hj hl :=
    a.limit (v+1) (by omega) (i+1) (j+1) (l+1) (by omega) (by omega)
      (by omega) (by omega) (by omega)

def restore (s : State k) (b : Schedule n t) : ℕ → ℕ
  | 0 => if offered s 0 then 1 else 0
  | i+1 => if b.time i ≠ 0 then b.time i + 1 else if offered s (i+1) then 1 else 0

theorem restore_live (h : allowed s t) (b : Schedule n t) (i : ℕ) :
    restore s b i ≠ 0 ↔ needed (n+1) s i := by
  cases i with
  | zero => rw [now s (Nat.zero_le _), restore]; split <;> simp_all
  | succ i =>
    rw [restore]
    by_cases hi : i < k
    · rw [now s (by omega)]
      by_cases hb : b.time i ≠ 0
      · have ho := h.1 i (((b.live i).mp hb).resolve_right (by omega))
        simp [hb, ho]
      · simp [hb]
    · have hp : ¬pending s (i+1) := by rintro ⟨h', _⟩; omega
      have hq : ¬pending t i := by rintro ⟨h', _⟩; omega
      have hl := b.live i
      simp only [needed, hp, hq, false_or] at hl ⊢
      have ho : ¬offered s (i+1) := by simp [offered, hp]; omega
      split_ifs <;> grind

theorem restore_one (s : State k) (b : Schedule n t) (i : ℕ) :
    restore s b i = 1 ↔ served s t i := by
  cases i with
  | zero => simp [restore, served]
  | succ i =>
    have hb := b.live i
    have ho : offered s (i+1) → i < k := by
      rintro (⟨h, _⟩ | h) <;> omega
    simp only [restore, served, Nat.succ_sub_one]
    unfold needed at hb
    split_ifs <;> grind

theorem restore_later (s : State k) (b : Schedule n t) {i v : ℕ}
    (hv : 1 < v) (h : restore s b i = v) : 0 < i ∧ b.time (i-1) = v-1 := by
  cases i with
  | zero => rw [restore] at h; split at h <;> omega
  | succ i =>
    rw [restore] at h
    rw [Nat.succ_sub_one]
    split_ifs at h <;> omega

def prepend (h : allowed s t) (b : Schedule n t) : Schedule (n+1) s where
  time := restore s b
  live := restore_live h b
  deadline i := by
    cases i with
    | zero => rw [restore]; split <;> omega
    | succ i =>
      have := b.deadline i
      rw [restore]
      split_ifs <;> omega
  release i hi := by
    cases i with
    | zero => omega
    | succ i =>
      have hb := b.release i
      have ho : offered s (i+1) → i < k := by
        rintro (⟨h', _⟩ | h') <;> omega
      rw [restore] at hi ⊢
      split_ifs at hi ⊢ <;> grind
  limit v hv i j l hij hjl hi hj hl := by
    by_cases eq : v = 1
    · subst eq
      exact h.2 i j l hij hjl ((restore_one s b i).mp hi)
        ((restore_one s b j).mp hj) ((restore_one s b l).mp hl)
    have hv' : 1 < v := by omega
    obtain ⟨hi', ei⟩ := restore_later s b hv' hi
    obtain ⟨hj', ej⟩ := restore_later s b hv' hj
    obtain ⟨hl', el⟩ := restore_later s b hv' hl
    exact b.limit (v-1) (by omega) (i-1) (j-1) (l-1) (by omega) (by omega) ei ej el

theorem next_prepend (h : allowed s t) (b : Schedule n t) : (prepend h b).next = t := by
  funext i
  have he := b.live i.val
  have hi := i.isLt
  simp only [needed, pending, not_le.mpr hi, false_and, or_false, exists_prop, hi, true_and,
    Fin.eta] at he
  simp only [next, prepend, restore]
  split_ifs <;> simp_all; omega

theorem drop_prepend (h : allowed s t) (b : Schedule n t) (i : ℕ) :
    (prepend h b).drop.time i = b.time i := by
  simp only [drop, prepend, restore]
  split_ifs <;> omega

theorem restore_drop (a : Schedule (n+1) s) (i : ℕ) : restore s a.drop i = a.time i := by
  have hl := a.live i
  have hu := a.deadline i
  have hr := a.release i
  have ho : offered s i → a.time i ≠ 0 := by
    intro ho
    exact hl.mpr ((now s (by rcases ho with ⟨hi, _⟩ | hi <;> omega)).mpr ho)
  have he : a.time i = 1 → offered s i := fun he => ((a.serves i).mpr he).1
  cases i <;> simp only [restore, drop] <;> split_ifs <;> grind

/-- For each legal choice the continuations are exactly the shorter schedules. -/
private def fiber (n : ℕ) (h : allowed s t) :
    {a : Schedule (n+1) s // a.next = t} ≃ Schedule n t where
  toFun a := a.property ▸ a.val.drop
  invFun b := ⟨prepend h b, next_prepend h b⟩
  left_inv a := by
    rcases a with ⟨a, rfl⟩
    exact Subtype.ext (ext (restore_drop a))
  right_inv b := by
    apply ext
    intro i
    have transport (u : State k) (c : Schedule n u) (he : u = t) :
        (he ▸ c : Schedule n t).time i = c.time i := by subst he; rfl
    exact (transport _ _ _).trans (drop_prepend h b i)

end Schedule

def start (k : ℕ) : State k := fun _ => false

theorem needed_start (i : ℕ) : needed n (start k) i ↔ k ≤ i ∧ i < k+n := by
  simp [needed, pending, start]

def timeOf (w : Word n k) (i : ℕ) : ℕ :=
  if h : k ≤ i ∧ i < k+n then entry w ⟨i-k, by omega⟩ + 1 else 0

theorem timeOf_entry (w : Word n k) (i : Fin n) :
    timeOf w (k+i.val) = entry w i + 1 := by
  simp [timeOf]

theorem timeOf_nonzero {w : Word n k} {i v : ℕ} (hv : v ≠ 0) (h : timeOf w i = v) :
    ∃ j : Fin n, i = k + j.val ∧ entry w j + 1 = v := by
  unfold timeOf at h
  split at h
  · exact ⟨⟨i-k, by omega⟩, by dsimp; omega, h⟩
  · omega

def schedule (w : {w : Word n k // valid w}) : Schedule n (start k) where
  time := timeOf w.val
  live i := by rw [needed_start]; unfold timeOf; split <;> simp_all
  deadline i := by
    unfold timeOf
    split
    · rename_i h
      have := (w.val ⟨i-k, by omega⟩).isLt
      simp only [entry]
      omega
    · omega
  release i hi := by
    unfold timeOf at hi ⊢
    split <;> simp_all [entry]; omega
  limit v hv i j l hij hjl hi hj hl := by
    obtain ⟨a, ha, ea⟩ := timeOf_nonzero hv hi
    obtain ⟨b, hb, eb⟩ := timeOf_nonzero hv hj
    obtain ⟨c, hc, ec⟩ := timeOf_nonzero hv hl
    apply w.property ⟨(a,b,c), by exact ⟨by change a < b; omega, by change b < c; omega⟩⟩
    exact ⟨Nat.add_right_cancel (ea.trans eb.symm), Nat.add_right_cancel (eb.trans ec.symm)⟩

def readWord (a : Schedule n (start k)) (i : Fin n) : Fin (k+1) :=
  ⟨a.time (k+i.val) - (i.val + 1), by have := a.deadline (k+i.val); omega⟩

theorem read_entry (a : Schedule n (start k)) (i : Fin n) :
    entry (readWord a) i + 1 = a.time (k+i.val) := by
  have hl := ((a.live (k+i.val)).trans (needed_start _)).mpr (by omega)
  have := a.release _ hl
  simp only [entry, readWord]
  omega

theorem read_valid (a : Schedule n (start k)) : valid (readWord a) := by
  rintro ⟨⟨i,j,l⟩, hij, hjl⟩ ⟨e, f⟩
  change i < j at hij
  change j < l at hjl
  change entry _ i = entry _ j at e
  change entry _ j = entry _ l at f
  apply a.limit (entry (readWord a) i + 1) (by omega) (k+i.val) (k+j.val) (k+l.val)
    (by omega) (by omega)
  · exact (read_entry _ _).symm
  · rw [← read_entry, e]
  · rw [← read_entry, e, f]

/-- The empty pending set translates a schedule back to the original offsets. -/
def scheduleEquiv (n k : ℕ) : {w : Word n k // valid w} ≃ Schedule n (start k) where
  toFun := schedule
  invFun a := ⟨readWord a, read_valid a⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    have h := read_entry (schedule w) i
    rw [show (schedule w).time (k+i.val) = entry w.val i + 1 from timeOf_entry _ _] at h
    exact Nat.add_left_cancel (Nat.add_right_cancel h)
  right_inv a := by
    apply Schedule.ext
    intro i
    change timeOf (readWord a) i = a.time i
    by_cases hi : k ≤ i ∧ i < k+n
    · let j : Fin n := ⟨i-k, by omega⟩
      have e : i = k+j.val := by dsimp [j]; omega
      rw [e, timeOf_entry, read_entry]
    · have hz := (a.live i).trans (needed_start _)
      simp [timeOf, hi, show a.time i = 0 by by_contra h; exact hi (hz.mp h)]

open Matrix Polynomial

/-- Rows are input states, columns output states. The paper uses the transpose
and labels states by the complementary subset of filled positions. -/
def transfer (k : ℕ) : Matrix (State k) (State k) ℤ :=
  Matrix.of fun s t => if allowed s t then 1 else 0

/-- At the final step, none of the k extra positions may have been filled. -/
def finish (k : ℕ) : State k := fun _ => true

namespace Schedule

/-- Leave the final k positions pending by giving each its own deadline,
strictly after the n steps under consideration. -/
private def trailing (a : Schedule n s) : Prop :=
  ∀ i, n ≤ i → i < k+n → a.time i = i+1

private def paths (n : ℕ) (s : State k) :=
  univ.filter fun a : Schedule n s => a.trailing

private theorem drop_trailing (a : Schedule (n+1) s) : a.trailing ↔ a.drop.trailing := by
  constructor
  · intro h i hi hi'
    simp only [drop, h (i+1) (by omega) (by omega), Nat.add_sub_cancel]
  · intro h i hi hi'
    cases i with
    | zero => omega
    | succ i =>
      have e := h i (by omega) (by omega)
      simp only [drop] at e
      omega

private theorem paths_step (n : ℕ) (s : State k) :
    (paths (n+1) s).card =
      ∑ t : State k, if allowed s t then (paths n t).card else 0 := by
  rw [card_eq_sum_card_fiberwise (t := univ) (f := fun a : Schedule (n+1) s => a.next)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : allowed s t
  · rw [ite_eq_left h, paths, filter_comm, filter_filter, paths,
      ← Fintype.card_subtype, ← Fintype.card_subtype]
    refine Fintype.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter
      (fun a : Schedule (n+1) s => a.next = t) trailing).symm.trans <|
        (fiber n h).subtypeEquiv ?_)
    rintro ⟨a, rfl⟩
    exact a.drop_trailing
  · rw [ite_eq_right h, card_eq_zero, filter_eq_empty_iff]
    intro a _ ha
    exact h (ha ▸ a.legal)

private def idle (k : ℕ) : Schedule 0 (finish k) where
  time i := if i < k then i + 1 else 0
  live i := by simp [needed, pending, finish]
  deadline i := by split <;> omega
  release i hi := by split_ifs at hi ⊢ <;> omega
  limit v hv i j l hij hjl hi hj hl := by dsimp only at hi hj; split_ifs at hi hj <;> omega

private theorem paths_zero (s : State k) :
    (paths 0 s).card = if s = finish k then 1 else 0 := by
  by_cases h : s = finish k
  · subst s
    rw [ite_eq_left rfl, card_eq_one]
    refine ⟨idle k, ?_⟩
    ext a
    simp only [paths, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro ht
      apply ext
      intro i
      by_cases hi : i < k
      · simpa [idle, hi] using ht i (by omega) (by omega)
      · have hz : a.time i = 0 := by by_contra hn; have := a.support hn; omega
        simp [idle, hi, hz]
    · rintro rfl i hi hi'
      simp [idle, show i < k by omega]
  · rw [ite_eq_right h, paths, card_eq_zero, filter_eq_empty_iff]
    intro a _ ha
    apply h
    funext i
    have hi := i.isLt
    have he := (a.live i.val).mp (by rw [ha i.val (by omega) (by omega)]; omega)
    simpa [needed, pending, hi, not_le.mpr hi, finish] using he

private theorem paths_power (n : ℕ) (s : State k) :
    ((paths n s).card : ℤ) = (transfer k ^ n) s (finish k) := by
  induction n generalizing s with
  | zero => rw [paths_zero, pow_zero, Matrix.one_apply]; split <;> simp
  | succ n ih =>
    rw [paths_step, Nat.cast_sum, pow_succ', Matrix.mul_apply]
    refine sum_congr rfl fun t _ => ?_
    by_cases h : allowed s t <;> simp [h, transfer, ih]

/-- Append k unused positions. Their deadlines are later than any
possible service time of the original positions. -/
private def pad (a : Schedule n s) : Schedule (n+k) s where
  time i := if i < k+n then a.time i else if i < k+(n+k) then i+1 else 0
  live i := by
    have hl := a.live i
    unfold needed at hl ⊢
    by_cases h : i < k+n
    · simpa [h, show i < k+(n+k) by omega] using hl
    · have hp : ¬pending s i := by rintro ⟨hi, _⟩; omega
      simp only [h, hp, ↓reduceIte, false_or, show k ≤ i by omega, true_and]
      split <;> omega
  deadline i := by have := a.deadline i; split_ifs <;> omega
  release i hi := by have := a.release i; split_ifs at hi ⊢ <;> omega
  limit v hv i j l hij hjl hi hj hl := by
    have := a.deadline i
    by_cases h : l < k+n
    · exact a.limit v hv i j l hij hjl (by simpa [show i < k+n by omega] using hi)
        (by simpa [show j < k+n by omega] using hj) (by simpa [h] using hl)
    · dsimp only at hi hl
      split_ifs at hi hl <;> omega

private def restrict (n : ℕ) (a : Schedule (n+k) s) : Schedule n s where
  time i := if i < k+n then a.time i else 0
  live i := by
    have hl := a.live i
    unfold needed at hl ⊢
    by_cases h : i < k+n
    · simpa [h, show i < k+(n+k) by omega] using hl
    · have hp : ¬pending s i := by rintro ⟨hi, _⟩; omega
      simp [hp, h]
  deadline i := by have := a.deadline i; split <;> omega
  release i hi := by have := a.release i; split_ifs at hi ⊢ <;> omega
  limit v hv i j l hij hjl hi hj hl := by
    dsimp only at hi hj hl
    exact a.limit v hv i j l hij hjl (by split at hi <;> omega) (by split at hj <;> omega)
      (by split at hl <;> omega)

theorem card_eq_power (n : ℕ) (s : State k) :
    (Fintype.card (Schedule n s) : ℤ) = (transfer k ^ (n+k)) s (finish k) := by
  rw [← paths_power, ← card_univ, Nat.cast_inj]
  refine card_bij' (fun a _ => a.pad) (fun a _ => restrict n a) ?_ (fun _ _ => mem_univ _) ?_ ?_
  · intro a _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro i hi hi'
    simp [pad, show ¬i < k+n by omega, hi']
  · intro a _
    apply ext
    intro i
    have := a.support (i := i)
    simp only [pad, restrict]
    split_ifs <;> omega
  · intro a ha
    apply ext
    intro i
    have ht := (mem_filter.mp ha).2
    have := a.support (i := i)
    simp only [pad, restrict]
    split_ifs <;> first | rfl | exact (ht i (by omega) (by omega)).symm | omega

end Schedule

/-- The entry of the matrix power used in the paper, with pending bits
in place of filled bits and with inputs indexing rows. -/
theorem count_eq_transfer (n k : ℕ) :
    (count n k : ℤ) = (transfer k ^ (n+k)) (start k) (finish k) := by
  rw [count, Fintype.card_congr (scheduleEquiv n k), Schedule.card_eq_power]

/-- The forward vector identity checked in the Python verifier. -/
theorem recurrence_of_certificate {d k : ℕ} (c : ℕ → ℤ)
    (h : ∑ i ∈ range (d+1), c i • (transfer k ^ (i+k)).row (start k) = 0) (n : ℕ) :
    ∑ i ∈ range (d+1), c i * (count (n+i) k : ℤ) = 0 := by
  have e := congrArg (fun v => (v ᵥ* (transfer k ^ n)) (finish k)) h
  simp only [sum_vecMul, smul_vecMul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    zero_vecMul, Pi.zero_apply] at e
  rw [← e]
  refine sum_congr rfl fun i _ => ?_
  rw [count_eq_transfer, show n+i+k = i+k+n by omega, pow_add, Matrix.mul_apply]
  rfl

/-- Cayley-Hamilton gives an explicit monic annihilator of degree 2^k.
The sharper stable-rank bound is proved in the paper. -/
theorem characteristic_recurrence (k : ℕ) :
    (transfer k).charpoly.Monic ∧ (transfer k).charpoly.natDegree = 2^k ∧
    ∀ n, ∑ i ∈ range (2^k+1),
      (transfer k).charpoly.coeff i * (count (n+i) k : ℤ) = 0 := by
  have degree := (transfer k).charpoly_natDegree_eq_dim.trans (state_count k)
  refine ⟨(transfer k).charpoly_monic, degree, recurrence_of_certificate _ ?_⟩
  have h := (transfer k).aeval_self_charpoly
  rw [aeval_eq_sum_range, degree] at h
  have e := congrArg (fun A => (A * transfer k ^ k).row (start k)) h
  funext j
  have ej := congrFun e j
  simpa only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Matrix.sum_apply,
    Finset.sum_mul, smul_mul_assoc, Matrix.smul_apply, ← pow_add, zero_mul, Matrix.zero_apply,
    Pi.zero_apply] using ej

/-! ## Splitting a transition at its expiring bit

The finite certificates and the general rank proof use this decomposition.
-/

namespace Window

def prepend (b : Bool) (s : State k) : State (k+1) := Fin.cons b s

theorem sum_states {R : Type*} [AddCommMonoid R] (f : State (k+1) → R) :
    ∑ s, f s = ∑ s : State k, f (prepend false s) + ∑ s : State k, f (prepend true s) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Bool)), Fintype.sum_prod_type]
  simp [Fin.consEquiv_apply, prepend, add_comm]

@[simp] theorem pending_zero (b : Bool) (s : State k) :
    pending (prepend b s) 0 ↔ b = true := by
  simp [pending, prepend]

@[simp] theorem pending_succ (b : Bool) (s : State k) (i : ℕ) :
    pending (prepend b s) (i+1) ↔ pending s i := by
  simp [pending, prepend, Fin.cons]

@[simp] theorem offered_zero (b : Bool) (s : State k) :
    offered (prepend b s) 0 ↔ b = true := by
  simp [offered]

@[simp] theorem offered_succ (b : Bool) (s : State k) (i : ℕ) :
    offered (prepend b s) (i+1) ↔ offered s i := by
  simp [offered]

noncomputable def total (m : ℕ) (p : ℕ → Prop) :=
  ∑ i ∈ range m, if p i then 1 else 0

theorem total_succ (m : ℕ) (p : ℕ → Prop) :
    total (m+1) p = (if p 0 then 1 else 0) + total m (fun i => p (i+1)) := by
  rw [total, sum_range_succ', add_comm]
  rfl

theorem capacity_iff (m : ℕ) (p : ℕ → Prop) (h : ∀ i, p i → i < m) :
    capacity p ↔ total m p ≤ 2 := by
  rw [total, ← card_filter]
  let a := (range m).filter p
  constructor
  · intro hc
    change a.card ≤ 2
    by_cases ha : a.Nonempty
    · apply le_trans _ (card_le_two (a := a.min' ha) (b := a.max' ha))
      apply card_le_card
      intro i hi
      by_contra hne
      simp only [mem_insert, mem_singleton, not_or] at hne
      have hl := lt_of_le_of_ne (min'_le a i hi) (Ne.symm hne.1)
      have hr := lt_of_le_of_ne (le_max' a i hi) hne.2
      exact hc _ _ _ hl hr (mem_filter.mp (min'_mem a ha)).2
        (mem_filter.mp hi).2 (mem_filter.mp (max'_mem a ha)).2
    · simp [not_nonempty_iff_eq_empty.mp ha]
  · intro he i j l hij hjl hi hj hl
    have hm (u) (hu : p u) : u ∈ a := mem_filter.mpr ⟨mem_range.mpr (h u hu), hu⟩
    exact (not_lt.mpr he) (two_lt_card_iff.mpr
      ⟨i, j, l, hm i hi, hm j hj, hm l hl, hij.ne, (hij.trans hjl).ne, hjl.ne⟩)

/-- Once the expiring bit is removed there are k other old bits and one new bit. -/
def fits (c : ℕ) (s : State k) (t : State (k+1)) : Prop :=
  (∀ i, pending t i → offered s i) ∧
    total (k+1) (fun i => offered s i ∧ ¬ pending t i) ≤ c

theorem allowed_iff (b : Bool) (s : State k) (t : State (k+1)) :
    allowed (prepend b s) t ↔ fits (if b then 1 else 2) s t := by
  have h (i) (hi : served (prepend b s) t i) : i < k+1+1 := by
    rcases hi.1 with ⟨h, _⟩ | h <;> omega
  rw [allowed, capacity_iff _ _ h, total_succ, fits]
  cases b <;> simp [served]
  omega

theorem fits_cons (b d : Bool) (s : State k) (t : State (k+1)) (c : ℕ) :
    fits c (prepend b s) (prepend d t) ↔
      (d = true → b = true) ∧
      if b && !d then 0 < c ∧ fits (c-1) s t else fits c s t := by
  have split (p : ℕ → Prop) : (∀ i, p i) ↔ p 0 ∧ ∀ i, p (i+1) :=
    ⟨fun h => ⟨h 0, fun i => h (i+1)⟩, fun h i => by cases i; exact h.1; exact h.2 _⟩
  rw [fits, total_succ, split]
  cases b <;> cases d <;> simp [fits]
  constructor
  · rintro ⟨h, e⟩
    exact ⟨by omega, h, by omega⟩
  · rintro ⟨h₁, h, h₂⟩
    exact ⟨h, by omega⟩

theorem fits_zero (d : Bool) (s t : State 0) (c : ℕ) :
    fits c s (prepend d t) ↔ d = true ∨ 0 < c := by
  have ht (i : ℕ) : ¬ pending t i := by simp [pending]
  have h (j) (hj : pending (prepend d t) j) : offered s j := by
    cases j with
    | zero => exact Or.inr rfl
    | succ i => exact (ht i ((pending_succ d t i).mp hj)).elim
  rw [fits, and_iff_right h, total_succ]
  cases d <;> simp [total, offered]
  omega

end Window

end ConjectureLab.ShiftedArraysTable

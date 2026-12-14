module

public import ConjectureLab.CollatzPhaseRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A rank argument for a sequence of changing orders

Take d labels ordered in r+1 rows. In one step, whenever the left
member of a pair overtakes the right one, suppose it also overtakes
every label between them. Suppose the final row has the order of
the first one with the labels cyclically shifted by one. For every
positive rank k there must be a step at which the current occupant
of rank k is overtaken.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

namespace Rows

variable {d r i j k : ℕ} {A B : ℕ → ℕ}

def rank (d : ℕ) (A : ℕ → ℕ) (i : ℕ) : ℕ := ((range d).filter (fun j => A j < A i)).card

def Strict (d : ℕ) (A : ℕ → ℕ) : Prop := Set.InjOn A ↑(range d)

def Turn (d : ℕ) (A B : ℕ → ℕ) (j : ℕ) : Prop :=
  ∃ i < d, A i < A j ∧ B j < B i

def Nested (d : ℕ) (A B : ℕ → ℕ) : Prop :=
  ∀ i < d, ∀ j < d, ∀ k < d, A i < A k → A k < A j → B j < B i → B k < B i

theorem below (A : ℕ → ℕ) (hi : i < d) : rank d A i < d := by
  have sub : (range d).filter (fun j => A j < A i) ⊆ range d := filter_subset _ _
  have proper : (range d).filter (fun j => A j < A i) ⊂ range d := by
    refine ⟨sub, fun ge => ?_⟩
    have := (mem_filter.mp (ge (mem_range.mpr hi))).2
    exact lt_irrefl _ this
  exact (card_lt_card proper).trans_eq (card_range _)

theorem mono (hi : i < d) (lt : A i < A j) : rank d A i < rank d A j := by
  apply card_lt_card
  constructor
  · intro t ht
    obtain ⟨inD, l⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨inD, l.trans lt⟩
  · intro rev
    have := (mem_filter.mp (rev (mem_filter.mpr ⟨mem_range.mpr hi, lt⟩))).2
    exact lt_irrefl _ this

theorem lt_of_rank (hj : j < d) (lt : rank d A i < rank d A j) : A i < A j := by
  rcases lt_trichotomy (A i) (A j) with h | h | h
  · exact h
  · unfold rank at lt
    rw [h] at lt
    exact (lt_irrefl _ lt).elim
  exact (lt.not_ge (mono hj h).le).elim

theorem strict_rank (s : Strict d A) : Strict d (rank d A) := by
  intro i hi j hj eq
  rcases lt_trichotomy (A i) (A j) with h | h | h
  · exact ((mono (mem_range.mp hi) h).ne eq).elim
  · exact s hi hj h
  exact ((mono (mem_range.mp hj) h).ne eq.symm).elim

theorem exists_rank (s : Strict d A) (hk : k < d) : ∃ i < d, rank d A i = k := by
  have sub : (range d).image (rank d A) ⊆ range d := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (below A (mem_range.mp hi))
  have eq := eq_of_subset_of_card_le sub (card_image_of_injOn (strict_rank s)).ge
  have h : k ∈ (range d).image (rank d A) := eq.symm ▸ mem_range.mpr hk
  obtain ⟨i, hi, e⟩ := mem_image.mp h
  exact ⟨i, mem_range.mp hi, e⟩

private theorem rank_stays_high (a : Strict d A) (b : Strict d B) (nest : Nested d A B)
    (hk : k < d) (avoid : ∀ j < d, rank d A j = k → ¬ Turn d A B j)
    (hj : j < d) (high : k ≤ rank d A j) : k ≤ rank d B j := by
  obtain ⟨l, hl, atK⟩ := exists_rank a hk
  have sub : (range d).filter (fun i => A i < A l) ⊆
      (range d).filter (fun i => B i < B j) := by
    intro i hi
    obtain ⟨mem, lt⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem, ?_⟩
    have il := mono (mem_range.mp mem) lt
    have ij := lt_of_rank hj (il.trans_le (atK.le.trans high))
    apply lt_of_le_of_ne
    · apply le_of_not_gt
      intro swap
      apply avoid l hl atK
      refine ⟨i, mem_range.mp mem, lt, ?_⟩
      rcases high.eq_or_lt with eq | gt
      · have eq' := strict_rank a (mem_range.mpr hl) (mem_range.mpr hj) (atK.trans eq)
        exact eq'.symm ▸ swap
      · exact nest i (mem_range.mp mem) j hj l hl lt (lt_of_rank hj (atK.trans_lt gt)) swap
    exact fun eq => ij.ne (congrArg A (b mem (mem_range.mpr hj) eq))
  exact atK.ge.trans (card_le_card sub)

def rotate (d i : ℕ) := if i+1 < d then i+1 else 0

theorem forced {F : ℕ → ℕ → ℕ}
    (rows : ∀ t ≤ r, Strict d (F t))
    (nest : ∀ t < r, Nested d (F t) (F (t+1)))
    (last : ∀ i < d, rank d (F r) i = rank d (F 0) (rotate d i))
    (pos : 0 < k) (hk : k < d) :
    ∃ t < r, ∃ j < d, rank d (F t) j = k ∧ Turn d (F t) (F (t+1)) j := by
  by_contra! avoid
  have shift (i : ℕ) (hi : i < d) (high : k ≤ rank d (F 0) i) :
      k ≤ rank d (F 0) (rotate d i) := by
    rw [← last i hi]
    have keep (t : ℕ) (ht : t ≤ r) : k ≤ rank d (F t) i := by
      induction t with
      | zero => exact high
      | succ t ih =>
        exact rank_stays_high (rows t (by omega)) (rows _ ht) (nest t ht) hk
          (avoid t ht) hi (ih (by omega))
    exact keep r le_rfl
  have through (i : ℕ) (high : k ≤ rank d (F 0) i) (j : ℕ) (le : i ≤ j) (hj : j < d) :
      k ≤ rank d (F 0) j := by
    induction j, le using Nat.le_induction with
    | base => exact high
    | succ j _ ih =>
      have step := shift j (by omega) (ih (by omega))
      simpa only [rotate, ite_eq_left hj] using step
  obtain ⟨i, hi, ri⟩ := exists_rank (rows 0 (by omega)) hk
  obtain ⟨j, hj, rj⟩ := exists_rank (rows 0 (by omega)) (show 0 < d by omega)
  have start := shift (d-1) (by omega) (through i ri.ge _ (by omega) (by omega))
  rw [rotate, ite_eq_right (by omega : ¬ d-1+1 < d)] at start
  have := through 0 start j (by omega) hj
  omega

theorem rotated_rank {b : ℕ} (pos : 0 < b)
    (last : ∀ i < d, b*A i = B (rotate d i)) (hi : i < d) :
    rank d A i = rank d B (rotate d i) := by
  have eq (j : ℕ) (hj : j < d) : A j < A i ↔ B (rotate d j) < B (rotate d i) := by
    rw [← last i hi, ← last j hj]
    exact ⟨fun lt => Nat.mul_lt_mul_of_pos_left lt pos, Nat.lt_of_mul_lt_mul_left⟩
  apply card_nbij (rotate d)
  · intro j hj
    obtain ⟨mem, lt⟩ := mem_filter.mp hj
    have bj := mem_range.mp mem
    exact mem_filter.mpr ⟨mem_range.mpr (by unfold rotate; split <;> omega), (eq _ bj).mp lt⟩
  · intro j hj k hk e
    have bj := mem_range.mp (mem_filter.mp hj).1
    have bk := mem_range.mp (mem_filter.mp hk).1
    unfold rotate at e
    split at e <;> split at e <;> omega
  · intro j hj
    obtain ⟨mem, lt⟩ := mem_filter.mp hj
    have bj := mem_range.mp mem
    let k := if j = 0 then d-1 else j-1
    have small : k < d := by unfold k; split <;> omega
    have rot : rotate d k = j := by unfold rotate k; split_ifs <;> omega
    refine ⟨k, mem_filter.mpr ⟨mem_range.mpr small, (eq k small).mpr ?_⟩, rot⟩
    rwa [rot]

end Rows

end Periods
end ConjectureLab.Collatz

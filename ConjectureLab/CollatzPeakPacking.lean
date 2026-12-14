module

public import ConjectureLab.CollatzPeakSpacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Disjoint time intervals at changes of slope

Assign a single integer to each vertex and the next q-p integers
to each break as well. All these integers are distinct. Reserving
the final interval costs q-p at the high end.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Peaks

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints Periods

variable {S : Set ℕ}

open Markers (Record)
open RecordSteps (Neighbor)

open scoped Classical

def breaks (S : Set ℕ) (n p : ℕ) : Finset ℕ :=
  (vertices n p).filter (Break S)

def times (S : Set ℕ) (h x : ℕ) : Finset ℕ :=
  Icc (age S x) (age S x + if Break S x then h else 0)

theorem RecordLap.disjoint (c : RecordLap S n p q v) (hx : x ∈ vertices n p)
    (hy : y ∈ vertices n p) (l : age S x < age S y) :
    Disjoint (times S (q-p) x) (times S (q-p) y) := by
  apply disjoint_left.mpr
  intro i a b
  have r := (mem_Icc.mp a).2
  have s := (mem_Icc.mp b).1
  split at r
  · rename_i e
    have := c.after_break hx hy l e
    omega
  omega

theorem RecordLap.pairwise (c : RecordLap S n p q v) :
    (↑(vertices n p) : Set ℕ).PairwiseDisjoint (times S (q-p)) := by
  intro x hx y hy ne
  rcases lt_trichotomy (age S x) (age S y) with h | h | h
  · exact c.disjoint hx hy h
  · exact (ne (c.ages hx hy h)).elim
  exact (c.disjoint hy hx h).symm

theorem RecordLap.count (c : RecordLap S n p q v) :
    ((vertices n p).biUnion (times S (q-p))).card =
      p + (breaks S n p).card * (q-p) := by
  have vert : (vertices n p).card = p := by
    rw [vertices,card_image_of_injOn c.lap.simple,card_range]
  have card (x : ℕ) : (times S (q-p) x).card =
      1 + if Break S x then q-p else 0 := by
    rw [times,Nat.card_Icc]
    omega
  rw [card_biUnion c.pairwise]
  simp_rw [card]
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,vert]
  simp [breaks]

theorem RecordLap.span (c : RecordLap S n p q v)
    (lo : ∀ x ∈ vertices n p, a ≤ age S x) (hi : ∀ x ∈ vertices n p, age S x ≤ b) :
    a+p+((breaks S n p).card-1)*(q-p) ≤ b+1 := by
  have sub : (vertices n p).biUnion (times S (q-p)) ⊆ Icc a (b+(q-p)) := by
    intro i h
    obtain ⟨x,hx,m⟩ := mem_biUnion.mp h
    obtain ⟨l,r⟩ := mem_Icc.mp m
    exact mem_Icc.mpr ⟨(lo _ hx).trans l,r.trans
      (Nat.add_le_add (hi _ hx) (by split <;> omega))⟩
  have le := card_le_card sub
  rw [c.count,Nat.card_Icc] at le
  have := (lo _ c.lap.start).trans (hi _ c.lap.start)
  rw [Nat.sub_mul,one_mul]
  have pos : 0 < (breaks S n p).card := by
    obtain ⟨x,hx,m⟩ := exists_max_image (vertices n p) (age S) ⟨_,c.lap.start⟩
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,final_break c.lap c.sources hx m⟩⟩
  have h := Nat.le_mul_of_pos_left (q-p) pos
  omega

end
end Peaks
end ConjectureLab.Collatz

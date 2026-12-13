module

public import ConjectureLab.CollatzWheelReader
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A uniform bound for complete timed visit schedules

Record a zero for a nonvisit and the ternary word otherwise.
Read all p positions, cutting the circuit at its least marked
phase. At most 2304 such schedules can occur at a fixed sharp
record. No bound on the number of integer circuits is inferred.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordWheel
open Finset

noncomputable section

open Choices Cuts Partners Savings Markers Separation Tally Transitions Itinerary ReturnRotation


variable {X T : ℕ → ℕ} {p u n w : ℕ}

abbrev Timetable (p : ℕ) := Fin p → ℕ

def timetable (X : ℕ → ℕ) (p : ℕ) : Timetable p := fun j => symbol (X j.val)

def assemble (p n w : ℕ) (k : Signature) : Timetable p := fun t =>
  ∑ i ∈ range n, if readTime k n w i=t.val then readWord k n w i else 0

def decode (p u : ℕ) (k : Signature) := assemble p (27*u-17*p) (12*p-19*u) k

def alternatives (p u : ℕ) := univ.image (decode p u)

theorem limit (p u : ℕ) : (alternatives p u).card ≤ 2304 :=
  card_image_le.trans_eq (card_univ.trans signature_card)

theorem Listing.assemble_eq (l : Listing X p u n w T) (s : Sharp p u) :
    assemble p n w (signature X T n) = timetable X p := by
  funext t
  rw [assemble,timetable]
  by_cases v : Visit (X t.val)
  · obtain ⟨i,hi,e⟩ := l.complete t.isLt v
    rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
    · rw [l.read_time s hi,l.read_word s hi,e,ite_eq_left rfl]
    · intro j hj ne
      rw [l.read_time s (mem_range.mp hj)]
      apply ite_eq_right
      intro q
      have f := (l.spec j (mem_range.mp hj).le).2.2
      have g := (l.spec i hi.le).2.2
      rw [q] at f
      rw [e] at g
      exact ne (f.symm.trans g)
  · rw [symbol,dite_eq_right v]
    apply sum_eq_zero
    intro i m
    have lt := mem_range.mp m
    rw [l.read_time s lt]
    apply ite_eq_right
    intro eq
    apply v
    rw [← eq]
    exact (l.spec i lt.le).2.1

theorem Listing.decode_eq (l : Listing X p u n w T) (s : Sharp p u) :
    decode p u (signature X T n) = timetable X p := by
  have a := l.elapsed
  have b := l.rises
  rw [decode,show 27*u-17*p=n by omega,show 12*p-19*u=w by omega]
  exact l.assemble_eq s

theorem Listing.member (l : Listing X p u n w T) (s : Sharp p u) :
    timetable X p ∈ alternatives p u :=
  mem_image.mpr ⟨_,mem_univ _,l.decode_eq s⟩

theorem schedules (a : Lap X p u) (s : Sharp p u) (lp : 27 < p) :
    ∃ i < p, Visit (X i) ∧ timetable (fromTime (roll X p) i) p ∈ alternatives p u := by
  obtain ⟨_,_,g⟩ := (periodic a s.toRecord lp).grid
  obtain ⟨i,lt,T,l⟩ := g.listing
  have v : Visit (roll X p i) := l.start
  rw [roll_initial a lt.le] at v
  exact ⟨i,lt,v,l.member s⟩

end
end RecordWheel
end ConjectureLab.Collatz

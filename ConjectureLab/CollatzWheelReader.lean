module

public import ConjectureLab.CollatzWheelOffsets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Recovering a visit and its exact time

The first cumulative count above the rank identifies the symbol.
The integer clock then gives its position in binary steps
relative to the least marked phase.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordWheel
open Finset

noncomputable section

open Choices Cuts Partners Savings Markers Separation Tally Transitions Itinerary ReturnRotation


variable {X T : ℕ → ℕ} {p u n w i : ℕ}

def selects (k : Signature) (n r : ℕ) (j : Slot) : Bool :=
  decide (r < readCount k n j ∧ ∀ a : Slot, a < j → readCount k n a ≤ r)

def readWord (k : Signature) (n w i : ℕ) : ℕ :=
  ∑ j : Slot, if selects k n (slot n w i) j then word j else 0

def readTime (k : Signature) (n w i : ℕ) : ℕ :=
  19*i+27*(i*w/n)+place (readWord k n w i) - place (readWord k n w 0)

theorem selected_unique {k : Signature} {r : ℕ} {a b : Slot}
    (f : selects k n r a) (g : selects k n r b) : a=b := by
  rw [selects,decide_eq_true_eq] at f g
  rcases lt_trichotomy a b with lt|e|lt
  · exact (f.1.not_ge (g.2 _ lt)).elim
  · exact e
  · exact (g.1.not_ge (f.2 _ lt)).elim

theorem Listing.select (l : Listing X p u n w T) (s : Sharp p u)
    (hi : i < n) {j : Slot} {a : ℕ} (m : Mark (X (T i)) j a) :
    selects (signature X T n) n (slot n w i) j := by
  rw [selects,decide_eq_true_eq]
  constructor
  · rw [l.recover s,boundary,← l.rank_test hi]
    exact point_cut m
  · intro r lt
    rw [l.recover s,boundary,← not_lt,← l.rank_test hi]
    exact (before_cut m lt).not_ge

theorem Listing.read_word (l : Listing X p u n w T) (s : Sharp p u) (hi : i < n) :
    readWord (signature X T n) n w i = symbol (X (T i)) := by
  obtain ⟨j,a,m⟩ := visit_mark.mp (l.spec i hi.le).2.1
  have ok := l.select s hi m
  rw [readWord,sum_eq_single_of_mem j (mem_univ _),ite_eq_left ok]
  · exact (symbol_eq (List.get_mem words j) (show X (T i)/3^a=word j from m)).symm
  · intro b _ ne
    exact ite_eq_right (fun z => ne (selected_unique z ok))

theorem Listing.read_time (l : Listing X p u n w T) (s : Sharp p u) (hi : i < n) :
    readTime (signature X T n) n w i = T i := by
  rw [readTime,l.read_word s hi,l.read_word s l.rules.pos,l.first]
  have h := l.time hi.le
  unfold position at h
  omega

end
end RecordWheel
end ConjectureLab.Collatz

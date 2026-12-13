module

public import ConjectureLab.CollatzWheelSchedules
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The four wrap transitions on a record circuit

Above 72000 each consecutive pair belongs to the original
eighteen rows, even at an optional deletion. The resulting wrap
word is the lower mechanical word of rational slope w/n.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordWheel
open Finset

noncomputable section

open Choices Cuts Partners Savings Markers Separation Tally Transitions Itinerary ReturnRotation


variable {X T : ℕ → ℕ} {p u n w i : ℕ}

theorem Listing.hop (l : Listing X p u n w T) (hi : i < n) (floor : ∀ t, 72000 ≤ X t) :
    ∃ j k a b, Hop 72000 (fromTime X (T i)) (T (i+1)-T i) j k a b := by
  have q := l.strict (j := i+1) (Nat.lt_succ_self i) hi
  obtain ⟨_,a,c⟩ := l.spec i hi.le
  obtain ⟨_,b,d⟩ := l.spec (i+1) hi
  obtain ⟨j,r,v⟩ := visit_mark.mp a
  obtain ⟨k,s,f⟩ := visit_mark.mp b
  refine ⟨j,k,r,s,by omega,fun _ _ => floor _,fun t _ => (l.rotate (T i)).edge t,v,?_,?_⟩
  · rwa [fromTime,Nat.add_sub_of_le q.le]
  · intro t p lt hit
    have z := visits_strict (show T i < T i+t by omega) a
    have u := visits_strict (show T i+t < T (i+1) by omega) (show Visit (X (T i+t)) from hit)
    omega

theorem Listing.wrap (l : Listing X p u n w T) (hi : i < n) (floor : ∀ t, 72000 ≤ X t) :
    i*w/n + carry (symbol (X (T i))) (symbol (X (T (i+1)))) = (i+1)*w/n := by
  obtain ⟨j,k,a,b,h⟩ := l.hop hi floor
  have q := l.strict (j := i+1) (Nat.lt_succ_self i) hi
  have last : X (T (i+1))/3^b=word k := by
    have z := h.last
    rwa [fromTime,Nat.add_sub_of_le q.le] at z
  have e := symbol_eq (List.get_mem words j) (show X (T i)/3^a=word j from h.first)
  have f := symbol_eq (List.get_mem words k) last
  have r : place (word j)+(T (i+1)-T i) =
      19+27*carry (word j) (word k) + place (word k) := (rows _ (h.graph le_rfl)).1
  have x := l.time hi.le
  have y := l.time (i := i+1) hi
  unfold position at x y
  rw [e] at x
  rw [f] at y
  rw [e,f]
  unfold word at r
  omega

theorem Listing.wraps_sum (l : Listing X p u n w T) (floor : ∀ t, 72000 ≤ X t) (hi : i ≤ n) :
    ∑ j ∈ range i, carry (symbol (X (T j))) (symbol (X (T (j+1)))) = i*w/n := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ,ih (by omega)]
    exact l.wrap hi floor

theorem Listing.proper (l : Listing X p u n w T) (floor : ∀ t, 72000 ≤ X t) (hi : i < n) :
    ∑ j ∈ range i, carry (symbol (X (T j))) (symbol (X (T (j+1)))) = ⌊i*angle⌋₊ := by
  rw [l.wraps_sum floor hi.le,l.rules.floor hi]

end
end RecordWheel
end ConjectureLab.Collatz

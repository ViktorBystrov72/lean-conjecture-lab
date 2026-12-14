module

public import ConjectureLab.CollatzWheelOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# All record circuits longer than 27 meet the height condition

A record circuit is simple and cannot meet the closed set {0,1,2}.
The gap theorem for the optional deletion graph then puts all
vertices above the height needed to count visits.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordWheel
open Finset

noncomputable section

open Choices Cuts Partners Savings Markers Separation Tally Transitions Itinerary ReturnRotation


variable {X : ℕ → ℕ} {p u : ℕ}

def fromTime (X : ℕ → ℕ) (i j : ℕ) := X (i+j)

structure Tour (X : ℕ → ℕ) (p u : ℕ) : Prop extends Circuit X p where
  total : weight X p = u
  best : Record p u
  longer : 27 < p

theorem periodic (a : Lap X p u) (r : Record p u) (l : 27 < p) :
    Tour (roll X p) p u := ⟨roll_circuit a (by omega),roll_weight a,r,l⟩

theorem Tour.lap (f : Tour X p u) : Lap X p u :=
  ⟨fun i _ => f.edge i,f.loop,f.total⟩

theorem weight_add (X : ℕ → ℕ) (i j : ℕ) :
    weight X (i+j) = weight X i + weight (fromTime X i) j := by
  induction j with
  | zero => simp [weight]
  | succ j ih =>
    rw [← Nat.add_assoc,weight_next,weight_next _ j,ih]
    simp [fromTime,Nat.add_assoc]

theorem Tour.rotate (f : Tour X p u) (i : ℕ) : Tour (fromTime X i) p u where
  long := f.long
  edge j := by simp only [fromTime,← Nat.add_assoc]; exact f.edge _
  period j := by simp only [fromTime,← Nat.add_assoc,f.period]
  total := by
    have l := weight_add X i p
    rw [Nat.add_comm i p,weight_add,f.total] at l
    have e : fromTime X p=X := by funext j; rw [fromTime,Nat.add_comm,f.period]
    rw [e] at l
    omega
  best := f.best
  longer := f.longer

theorem Tour.above_two (f : Tour X p u) (i : ℕ) : 3 ≤ X i := by
  by_contra! bad
  have low (j : ℕ) : fromTime X i j ≤ 2 := by
    induction j with
    | zero => rw [fromTime, Nat.add_zero]; omega
    | succ j ih =>
      rcases (f.rotate i).edge j with e|⟨a,e⟩ <;> omega
  have z := (f.rotate i).lap.bounded f.best (B := 2) (fun j _ => low j)
  exact (by have := f.longer; omega : False)

theorem Tour.high (f : Tour X p u) (i : ℕ) : 512 ≤ X i := by
  let Y := fromTime X i
  have c := f.rotate i
  have g := c.lap.path (A := fun n => 3 ≤ n) (fun j _ => c.above_two j)
  rcases Cuts.gap g f.long with ⟨_,_,e⟩|⟨a,_⟩
  · obtain ⟨_,_,_,h⟩ := parameters f.best f.longer (n := 0) (by omega)
    exact (Nat.lt_irrefl _ h.pos).elim
  · exact a.head

theorem Tour.count (f : Tour X p u) : p*17+visits X p=27*u :=
  nine f.lap (fun j _ => (show 297 ≤ 512 by decide).trans (f.high j))

theorem Tour.parameters (f : Tour X p u) :
    ∃ w, p=19*visits X p+27*w ∧ u=12*visits X p+17*w ∧ Schedule (visits X p) w :=
  RecordWheel.parameters f.best f.longer f.count

theorem Tour.number (f : Tour X p u) (i : ℕ) : visits (fromTime X i) p = visits X p := by
  have := (f.rotate i).count
  have := f.count
  omega

end
end RecordWheel
end ConjectureLab.Collatz

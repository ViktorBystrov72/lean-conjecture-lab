module

public import ConjectureLab.CollatzWheelClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The marked phases follow a modular permutation

Order the visits by their real coordinates. The visit with time
index i then has rank i*w mod n, starting at zero. In particular
all the modular ranks are different.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace RecordWheel
open Finset

noncomputable section

open Choices Cuts Partners Savings Markers Separation Tally Transitions Itinerary ReturnRotation


variable {X T : ℕ → ℕ} {p u n w i j : ℕ}

def reading (X T : ℕ → ℕ) (i : ℕ) := theta (X (T i))

def slot (n w i : ℕ) := i*w%n

theorem slot_eq (i w n : ℕ) : slot n w i+n*(i*w/n)=i*w := Nat.mod_add_div _ _

theorem slot_lt (pn : 0 < n) (w i : ℕ) : slot n w i < n := Nat.mod_lt _ pn

theorem Listing.ordered (l : Listing X p u n w T) (lt : i < j) (hi : j < n) :
    (reading X T i < reading X T j ∧ slot n w i < slot n w j) ∨
      (reading X T j < reading X T i ∧ slot n w j < slot n w i) := by
  obtain ⟨b,f,a⟩ := l.pair lt hi
  have z := slot_eq j w n
  rw [← f,Nat.mul_add] at z
  have q := slot_eq i w n
  rcases a.order with ⟨r,e,_⟩|⟨r,e,_⟩
  · rw [Nat.sub_mul] at e
    exact .inl ⟨r,by omega⟩
  · rw [Nat.sub_mul] at e
    exact .inr ⟨r,by omega⟩

theorem Listing.order_iff (l : Listing X p u n w T) (a : i < n) (b : j < n) :
    reading X T i < reading X T j ↔ slot n w i < slot n w j := by
  rcases lt_trichotomy i j with lt|e|lt
  · rcases l.ordered lt b with ⟨v,f⟩|⟨v,f⟩ <;> simp [v,f,v.not_gt,f.not_gt]
  · simp [e]
  · rcases l.ordered lt a with ⟨v,f⟩|⟨v,f⟩ <;> simp [v,f,v.not_gt,f.not_gt]

theorem Listing.unique (l : Listing X p u n w T) (a : i < n) (b : j < n)
    (eq : slot n w i = slot n w j) : i=j := by
  rcases lt_trichotomy i j with lt|e|lt
  · have := l.ordered lt b
    rcases this with ⟨_,h⟩|⟨_,h⟩ <;> omega
  · exact e
  · have := l.ordered lt a
    rcases this with ⟨_,h⟩|⟨_,h⟩ <;> omega

theorem Listing.full (l : Listing X p u n w T) (a : i < n) : ∃ j < n, slot n w j=i := by
  let f : Fin n → Fin n := fun j => ⟨_,slot_lt l.rules.pos w j.val⟩
  have inj : Function.Injective f := fun j k e =>
    Fin.ext (l.unique j.isLt k.isLt (congrArg Fin.val e))
  obtain ⟨j,e⟩ := Finite.surjective_of_injective inj ⟨i,a⟩
  exact ⟨j,j.isLt,congrArg Fin.val e⟩

theorem Listing.coprime (l : Listing X p u n w T) : Nat.Coprime n w := by
  rcases eq_or_lt_of_le (show 1 ≤ n from l.rules.pos) with e|gt
  · simp [← e]
  obtain ⟨j,_,eq⟩ := l.full gt
  have h := slot_eq j w n
  rw [eq] at h
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left n w) _)).mpr
    (h.symm ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_right n w) j)

end
end RecordWheel
end ConjectureLab.Collatz

module

public import ConjectureLab.CollatzMismatchSequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recognizing a first visit using the lengths alone
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

/-- A finite prefix with no five has not passed through 1. -/
theorem above (a : 0 < x) (f : ∀ i < n, symbol x i ≠ 5) :
    ∀ t < date x n, 1 < orbit shortcut t x := by
  induction n with
  | zero => simp [date]
  | succ n ih =>
    intro t l
    rw [date_step] at l
    rcases lt_or_ge t (date x n) with d|d
    · exact ih (fun i b => f i (by omega)) t d
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le d
    rw [shortcut_orbit_add]
    exact (jump a n).clear (f n (by omega)) s (by omega)

theorem state_one (a : 0 < x) (h : symbol x i = 5) :
    ∀ j > i, state x j = 1 := by
  have e : state x (i+1) = 1 := by rw [next,(jump a i).one h]
  intro j l
  induction j, l using Nat.le_induction with
  | base => exact e
  | succ j _ ih =>
    have z := jump a j
    rw [ih] at z
    rw [next,ih,z.one z.unit.1]

theorem forever_five (a : 0 < x) (h : symbol x i = 5) :
    ∀ j ≥ i, symbol x j = 5 := by
  intro j l
  rcases l.eq_or_lt with rfl|g
  · exact h
  have z := jump a j
  rw [state_one a h j g] at z
  exact z.unit.1

theorem hit_iff (a : 0 < x) : ReachesOne step x ↔ ∃ i, symbol x i = 5 := by
  constructor
  · intro g
    obtain ⟨t,e⟩ := (reachesOne_iff_shortcut _).mp g
    by_contra! c
    have l := date_lower a (t+1)
    exact (above a (n:=t+1) (fun i _ => c i) t (by omega)).ne' e
  rintro ⟨i,g⟩
  exact (reachesOne_iff_shortcut _).mpr ⟨date x (i+1),state_one a g _ (by omega)⟩

theorem short_iff (a : 0 < x) : ReachesOne step x ↔ ∃ i, symbol x i < 12079 := by
  constructor
  · intro g
    obtain ⟨i,e⟩ := (hit_iff a).mp g
    exact ⟨i,by omega⟩
  rintro ⟨i,h⟩
  exact reachesOne_of_shortcut_meeting (k:=date x i) (l:=0) rfl ((jump a i).short h)

end
end ConjectureLab.Collatz.Mismatch

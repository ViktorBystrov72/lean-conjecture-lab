module

public import ConjectureLab.CollatzTallyOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A first-return test for the ordinary conjecture

Jump to the first positive shortcut time below 8192 or in one
of the nine cylinders. Every jump takes at most 38 steps.
It suffices to prove eventual strict descent at the large
inputs of this section.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Tally
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation

variable {n k i : ℕ}

open scoped Classical in
def jumpTime (n : ℕ) := Nat.find (some_hit n)

def nextVisit (n : ℕ) := orbit shortcut (jumpTime n) n

theorem jump_spec (n : ℕ) :
    0 < jumpTime n ∧ jumpTime n ≤ 38 ∧ (nextVisit n < 8192 ∨ Visit (nextVisit n)) := by
  classical
  exact Nat.find_spec (some_hit n)

theorem jump_first (pos : 0 < i) (lt : i < jumpTime n) :
    8192 ≤ orbit shortcut i n ∧ ¬ Visit (orbit shortcut i n) := by
  classical
  have h := Nat.find_min (some_hit n) lt
  have b := (jump_spec n).2.1
  exact ⟨le_of_not_gt (fun e => h ⟨pos,by omega,.inl e⟩),fun e => h ⟨pos,by omega,.inr e⟩⟩

theorem elapsed (k n : ℕ) :
    ∃ t, k ≤ t ∧ t ≤ 38*k ∧ orbit nextVisit k n = orbit shortcut t n := by
  induction k generalizing n with
  | zero => exact ⟨0,le_rfl,le_rfl,rfl⟩
  | succ k ih =>
    obtain ⟨t,a,b,c⟩ := ih (nextVisit n)
    obtain ⟨p,l,_⟩ := jump_spec n
    refine ⟨jumpTime n+t,by omega,by omega,?_⟩
    rw [orbit,c,shortcut_orbit_add]; rfl

theorem on_section (k n : ℕ) (hit : n < 8192 ∨ Visit n) :
    orbit nextVisit k n < 8192 ∨ Visit (orbit nextVisit k n) := by
  induction k generalizing n with
  | zero => exact hit
  | succ k ih => exact ih _ (jump_spec n).2.2

theorem past_one (atOne : orbit shortcut k n = 1) (le : k ≤ i) :
    orbit shortcut i n ≤ 2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [shortcut_orbit_add,atOne]
  induction j with
  | zero => decide
  | succ j ih =>
    rw [shortcut_orbit_add]
    change shortcut (orbit shortcut j 1) ≤ 2
    have := shortcut_positive (by decide : 0 < 1) j
    rcases (by omega : orbit shortcut j 1 = 1 ∨ orbit shortcut j 1 = 2) with e|e <;>
      rw [e] <;> decide

theorem reaches_iff (pn : 0 < n) :
    ReachesOne step n ↔ ∃ k, orbit nextVisit k n < 8192 := by
  constructor
  · intro h
    obtain ⟨k,e⟩ := (reachesOne_iff_shortcut n).mp h
    obtain ⟨_,le,_,eq⟩ := elapsed k n
    exact ⟨k,by rw [eq]; exact (past_one e le).trans_lt (by decide)⟩
  · rintro ⟨k,lt⟩
    obtain ⟨t,_,_,eq⟩ := elapsed k n
    rw [eq] at lt
    exact reachesOne_of_shortcut_meeting (k := t) (l := 0) rfl
      (small_reaches (shortcut_positive pn t) lt)

theorem descent_iff : CollatzConjecture ↔
    ∀ n, 8192 ≤ n → Visit n → ∃ k, orbit nextVisit k n < n := by
  constructor
  · intro h x hx _
    have pos : 0 < x := by omega
    obtain ⟨k,lt⟩ := (reaches_iff pos).mp (h x pos)
    exact ⟨k,lt.trans_le hx⟩
  · intro h
    have fromWord (x : ℕ) (pos : 0 < x) (word : x < 8192 ∨ Visit x) :
        ReachesOne step x := by
      induction x using Nat.strong_induction_on with
      | ind x ih =>
        by_cases low : x < 8192
        · exact small_reaches pos low
        have v := word.resolve_left low
        obtain ⟨k,lt⟩ := h x (le_of_not_gt low) v
        have w := on_section k x (.inr v)
        obtain ⟨t,_,_,eq⟩ := elapsed k x
        rw [eq] at lt w
        exact reachesOne_of_shortcut_meeting (k := t) (l := 0) rfl
          (ih _ lt (shortcut_positive pos t) w)
    intro x pos
    exact reachesOne_of_shortcut_meeting (k := jumpTime x) (l := 0) rfl
      (fromWord (nextVisit x) (shortcut_positive pos _) (jump_spec x).2.2)

end
end Tally
end ConjectureLab.Collatz

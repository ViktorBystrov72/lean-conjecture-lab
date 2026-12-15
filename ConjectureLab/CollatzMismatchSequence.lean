module

public import ConjectureLab.CollatzMismatchFive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterating the exit map and recording only the lengths
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

/-- Mathematical specification of the unique pair. Zero is outside the problem. -/
theorem select_pair (x : ℕ) : ∃ b : ℕ × ℕ, 0 < x → Jump x b.1 b.2 := by
  rcases Nat.eq_zero_or_pos x with rfl|a
  · exact ⟨(0,0),by simp⟩
  obtain ⟨d,k,g⟩ := jump_exists a
  exact ⟨(d,k),fun _ => g⟩

def observation (x : ℕ) := Classical.choose (select_pair x)

def date (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => date x i + (observation (orbit shortcut (date x i) x)).1

def state (x i : ℕ) := orbit shortcut (date x i) x
def duration (x i : ℕ) := (observation (state x i)).1
def symbol (x i : ℕ) := (observation (state x i)).2

theorem state_pos (a : 0 < x) (i : ℕ) : 0 < state x i := shortcut_positive a _

theorem jump (a : 0 < x) (i : ℕ) : Jump (state x i) (duration x i) (symbol x i) :=
  Classical.choose_spec (select_pair _) (state_pos a i)

theorem date_step (x i : ℕ) : date x (i+1) = date x i + duration x i := by
  rw [date]
  rfl

theorem next (x i : ℕ) :
    state x (i+1) = orbit shortcut (duration x i) (state x i) := by
  rw [state,date_step,shortcut_orbit_add]
  rfl

theorem date_lower (a : 0 < x) (i : ℕ) : 2*i ≤ date x i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [date_step]
    have := (jump a i).bounds.1
    omega

theorem symbol_pos (a : 0 < x) (i : ℕ) : 0 < symbol x i :=
  lt_of_lt_of_le (by decide) (jump a i).bounds.2.1

theorem symbol_record (a : 0 < x) (i : ℕ) : Palindrome.Record (symbol x i) := by
  obtain ⟨_,_,_,_,_,_,f,_⟩ := jump a i
  exact f.suffix.record

end
end ConjectureLab.Collatz.Mismatch

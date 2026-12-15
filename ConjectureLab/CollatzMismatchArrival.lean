module

public import ConjectureLab.CollatzMismatchBefore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An exact ordinary first-visit recursion at the first mismatch
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

open Delays Fusion

theorem split_visit (t : ℕ) {D : ℕ} (a : AboveUntil t x 1) :
    Arrival x D ↔ ∃ d, D=t+d ∧ Arrival (orbit step t x) d := by
  have e (s : ℕ) : orbit step (t+s) x = orbit step s (orbit step t x) := by
    clear a
    induction t generalizing x with
    | zero => simp [orbit]
    | succ t ih => rw [Nat.succ_add]; exact ih
  constructor
  · rintro ⟨b,c⟩
    have l : t ≤ D := le_of_not_gt fun w => b.not_gt (a _ w)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    refine ⟨d,rfl,by rwa [← e],fun i g => ?_⟩
    rw [← e]
    exact c _ (by omega)
  rintro ⟨d,rfl,b,c⟩
  refine ⟨by rwa [e],fun i g => ?_⟩
  rcases lt_or_ge i t with l|l
  · exact a i l
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [e]
  exact c z (by omega)

/-- Only the mismatch position, the two ternary scales, and the exit time are needed. -/
theorem Frame.arrival (f : Frame n p x w j k) (h : Schedule n p u q v) (g : Peak x p w)
    (l : x ≤ n) (nonpower : ∀ s, x ≠ 2^s) (D : ℕ) :
    Arrival x D ↔ ∃ d, Arrival (orbit shortcut (j+1) x) d ∧
      D+Nat.log 3 x+rank w = j+rank (w+j+1)+Nat.log 3 (orbit shortcut (j+1) x)+d := by
  rw [split_visit _ (expand_above (f.clear h g l nonpower)),Periods.expand]
  have z := f.counts
  exact ⟨fun ⟨d,a,b⟩ => ⟨d,b,by omega⟩,fun ⟨d,a,b⟩ => ⟨d,by omega,a⟩⟩

theorem Frame.status (f : Frame n p x w j k) :
    ∃ y ∈ Palindrome.exits k, orbit shortcut (j+1) x = y ∧
      (ReachesOne step x ↔ ReachesOne step y) := by
  refine ⟨_,f.exit_mem,rfl,?_⟩
  exact ⟨fun a => reachesOne_of_shortcut_meeting
    (show orbit shortcut 0 (orbit shortcut (j+1) x) = orbit shortcut (j+1) x from rfl) a,
    fun b => reachesOne_of_shortcut_meeting
    (show orbit shortcut (j+1) x = orbit shortcut 0 (orbit shortcut (j+1) x) from rfl) b⟩

end
end ConjectureLab.Collatz.Mismatch

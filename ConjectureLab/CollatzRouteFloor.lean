module

public import ConjectureLab.CollatzRouteWindows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intervals that would stay above a common floor forever
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Partners Positions Fusion

variable {d r s z u X L D B T : ℕ}

def Fails (z : ℕ) := ¬3 ∣ z ∧ ¬ReachesOne step z

theorem Fails.next (h : Fails z) : Fails (step z) := by
  refine ⟨?_,fun ⟨k,e⟩ => h.2 ⟨k+1,e⟩⟩
  have := h.1
  rw [step]
  split <;> omega

theorem Fails.later (h : Fails z) (i : ℕ) : Fails (orbit step i z) := by
  induction i generalizing z with
  | zero => exact h
  | succ i ih => exact ih h.next

def Floor (z x : ℕ) := ∀ i, z ≤ orbit step i x

theorem floor_exists (h : ¬CollatzConjecture) :
    ∃ z, 1 < z ∧ ¬3 ∣ z ∧ Floor z z := by
  have e : ∃ z, Fails z := by
    unfold CollatzConjecture at h
    push Not at h
    obtain ⟨x,p,f⟩ := h
    obtain ⟨t,u⟩ := odd_clock p 1
    exact ⟨_,unit_target (show 0 < oddSteps t x by omega),
      fun b => f (reachesOne_of_shortcut_meeting (l := 0) (k := t) rfl b)⟩
  have a := Nat.find_spec e
  refine ⟨Nat.find e,?_,a.1,fun i => Nat.find_min' e (a.later i)⟩
  have := a.1
  have b : Nat.find e ≠ 1 := fun g => a.2 ⟨0,g⟩
  omega

theorem Floor.extend (h : Floor z z) (v : orbit step t x = z)
    (l : AboveUntil t x z) : Floor z x := by
  induction t generalizing x with
  | zero => exact (show x = z from v).symm ▸ h
  | succ t ih =>
    rintro (_|i)
    · exact (l 0 (Nat.succ_pos _)).le
    exact ih (x := step x) v (fun j g => l (j+1) (by omega)) i

theorem floor_iff :
    ¬CollatzConjecture ↔ ∃ z, 1 < z ∧ ¬3 ∣ z ∧ Floor z z := by
  refine ⟨floor_exists,?_⟩
  rintro ⟨z,p,_,f⟩ h
  obtain ⟨t,b⟩ := h z (by omega)
  exact p.not_ge ((f t).trans_eq b)

end
end ConjectureLab.Collatz.Route

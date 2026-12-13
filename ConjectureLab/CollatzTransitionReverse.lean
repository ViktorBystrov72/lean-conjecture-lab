module

public import ConjectureLab.CollatzTransitionMinimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A reverse certificate for a bounded prefix

The upper endpoint of the initial word gives a strict necessary
inequality at every intermediate position. Check it before
branching to the two possible shortcut predecessors.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Transitions
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally

variable {x m c k e a : ℕ}

def possible (m c k e z : ℕ) : Bool :=
  decide (m ≤ z) && decide ((3*m+1-min k e)*2^k*z < (3*m+1)*(3^e*(c+1)))

def backward (m c : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, e, z => possible m c 0 e z
  | k+1, e, z => possible m c (k+1) e z &&
      (backward m c k e (2*z) ||
        (decide (z%3=2) && decide (0 < e) && backward m c k (e-1) ((2*z-1)/3)))

theorem possible_of_prefix (high : ∀ l ≤ k, m ≤ orbit shortcut l x)
    (low : x < 3^a*(c+1)) (eq : oddSteps k x+a=e) :
    possible m c k e (orbit shortcut k x) = true := by
  simp only [possible,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨high k le_rfl,first_charge (fun l lt => high l lt.le) low eq⟩

theorem reverse_check (high : ∀ l ≤ k, m ≤ orbit shortcut l x)
    (low : x < 3^a*(c+1)) (eq : oddSteps k x+a=e) :
    backward m c k e (orbit shortcut k x) = true := by
  induction k generalizing e with
  | zero => exact possible_of_prefix high low eq
  | succ k ih =>
    have prev (l : ℕ) (le : l ≤ k) := high l (by omega)
    rw [backward,possible_of_prefix high low eq,Bool.true_and,Bool.or_eq_true]
    rw [shortcut_orbit_add]
    rw [oddSteps_add] at eq
    let z := orbit shortcut k x
    change backward m c k e (2*shortcut z) = true ∨ _
    change oddSteps k x+oddSteps 1 z+a=e at eq
    by_cases ev : z%2=0
    · left
      rw [show 2*shortcut z=z by simp [shortcut,ev]; omega]
      rw [show oddSteps 1 z=0 by simp [oddSteps,ev]] at eq
      exact ih prev (by omega)
    · right
      have val : 2*shortcut z=3*z+1 := by simp [shortcut,ev]; omega
      rw [show oddSteps 1 z=1 by simp [oddSteps,ev]] at eq
      change (decide (shortcut z%3=2) && decide (0 < e) &&
        backward m c k (e-1) ((2*shortcut z-1)/3)) = true
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      rw [show (2*shortcut z-1)/3=z by omega]
      exact ⟨⟨by omega,by omega⟩,ih prev (by omega)⟩

theorem Back.check (h : Back m c k e) : backward m c k e m = true := by
  obtain ⟨x,a,hi,r,p,l⟩ := h
  have q := reverse_check hi l p
  rwa [r] at q

end
end Transitions
end ConjectureLab.Collatz

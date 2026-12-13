module

public import ConjectureLab.CollatzTransitionPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The integer attached to a gap between visits

For consecutive visits the number of factors of three in the
path plus the initial depth exceeds the final depth. Their
difference depends only on the two marks and the elapsed time.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Transitions
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally

variable {Y : ℕ → ℕ} {i j : Slot} {a b t M : ℕ}

def shift (i j : Slot) (t : ℕ) := (17*t+1+phase j-phase i)/27

theorem phase_bound : ∀ i : Slot, 17 ≤ phase i ∧ phase i ≤ 72 := by decide +kernel

theorem tiny : ∀ i j : Slot, ∀ k : Fin 3,
    phase i%27 = (17*(k.val+1)+1+phase j)%27 → phase i < 17*(k.val+1)+1+phase j := by
  decide +kernel

theorem Hop.balance (h : Hop M Y t i j a b) (le : 297 ≤ M) :
    27*(weight Y t+a)+phase i = 27*b+17*t+1+phase j := by
  have f := between_marks (fun k l => le.trans (h.high k l)) h.walk h.first h.last
  rwa [h.once] at f

theorem Hop.difference (h : Hop M Y t i j a b) (le : 297 ≤ M) :
    weight Y t+a=b+shift i j t ∧ phase i+27*shift i j t=17*t+1+phase j := by
  have f := h.balance le
  have early : phase i < 17*t+1+phase j := by
    by_cases lt : t ≤ 3
    · have g := tiny i j ⟨t-1,by omega⟩
      dsimp only at g
      rw [Nat.sub_add_cancel h.pos] at g
      exact g (by omega)
    · have := (phase_bound i).2
      have := (phase_bound j).1
      omega
  unfold shift
  omega

theorem Hop.passage (h : Hop M Y t i j a b) :
    Passage (fun x => M ≤ x) (Y 0) t (weight Y t) 0 (Y t) := by
  have segment (k : ℕ) (lt : k ≤ t) :
      Passage (fun x => M ≤ x) (Y 0) k (weight Y k) 0 (Y k) := by
    induction k with
    | zero =>
      rw [show weight Y 0 = 0 by simp [weight]]
      exact .start (h.high 0 lt)
    | succ k ih =>
      rw [weight_next]
      exact .binary (ih (by omega)) (h.walk k lt) (h.high _ lt)
  exact segment t le_rfl

end
end Transitions
end ConjectureLab.Collatz

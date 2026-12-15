module

public import ConjectureLab.CollatzTiltSymmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite occupation sums for the pair under the common choice of digits
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

variable (θ : Bias)

def mean (t : ℕ) (P : Duo) := (digits θ t P.ref).map (P.follow t)
def visitSum (t : ℕ) (P : Duo) := collect (range t) (fun i => mean θ i P)

def advance (f : Duo → ℝ) (P : Duo) := mix θ P.ref (f (P.next 0)) (f (P.next 1))

variable (P : Duo) (f : Duo → ℝ)

theorem mean_zero : mean θ 0 P f = f P := by
  change f (P.follow 0 0) = f P
  simp [Duo.follow,branch,label,oddSteps,orbit]

theorem mean_const (t : ℕ) (r : ℝ) : mean θ t P (fun _ => r) = r :=
  digits_const θ _ _ _

theorem mean_succ (t : ℕ) : mean θ (t+1) P f =
    mix θ P.ref (mean θ t (P.next 0) f) (mean θ t (P.next 1) f) := by
  change digits θ (t+1) P.ref (fun z => f (P.follow (t+1) z)) = _
  rw [digits_succ]
  simp_rw [show ∀ z, P.follow (t+1) (2*z) = (P.next 0).follow t z from
    fun z => by simpa only [add_zero] using first_step P t z 0,first_step]
  rfl

theorem mean_advance (t : ℕ) : mean θ t P (advance θ f) = mean θ (t+1) P f := by
  induction t generalizing P with
  | zero => rw [mean_zero,mean_succ,mean_zero,mean_zero]; rfl
  | succ t ih => rw [mean_succ,ih,ih,mean_succ θ P f (t+1)]

theorem mean_add (t s : ℕ) :
    mean θ t P (fun Q => mean θ s Q f) = mean θ (t+s) P f := by
  induction t generalizing P with
  | zero => rw [zero_add,mean_zero]
  | succ t ih => rw [mean_succ,ih,ih,Nat.succ_add,mean_succ]

theorem visits_eq (t : ℕ) : visitSum θ t P f = ∑ i ∈ range t, mean θ i P f := rfl

theorem telescope (t : ℕ) :
    visitSum θ t P (advance θ f) + f P = visitSum θ t P f + mean θ t P f := by
  simp only [visits_eq,mean_advance]
  have e := sum_range_succ (fun s => mean θ s P f) t
  rwa [sum_range_succ',mean_zero] at e

theorem survival_anti : Antitone (fun t => mean θ t P Duo.alive) := by
  apply antitone_nat_of_succ_le
  intro t
  rw [← mean_advance]
  apply (mean θ t P).mono
  intro Q
  exact (mix_mono θ _ (alive_next Q 0) (alive_next Q 1)).trans_eq (mix_same θ _ _)

theorem survival_le (t : ℕ) : mean θ t P Duo.alive ≤ P.alive :=
  (survival_anti θ P (Nat.zero_le t)).trans_eq (mean_zero θ _ _)

end
end ConjectureLab.Collatz.Tilt

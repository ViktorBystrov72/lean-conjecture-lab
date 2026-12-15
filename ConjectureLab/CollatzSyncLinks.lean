module

public import ConjectureLab.CollatzSyncCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting an adjacent comparison across one odd step
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

def vertical (t x : ℕ) := mark (label t 0 x ≠ label t 1 (3*x+2))

theorem bits_risk (t : ℕ) : OnBits t (atRisk t) := by
  intro x y h
  change x%2^t = y%2^t at h
  have e (z : ℕ) : atRisk t z = atRisk t (z%2^t) := by
    simpa only [atRisk,add_zero] using congrArg (fun p => mark (¬p))
      (propext (meet_mod t 0 1 z))
  exact (e x).trans ((congrArg _ h).trans (e y).symm)

theorem vertical_eq (t x : ℕ) : vertical t x = atRisk (t+1) (2*x) := by
  have a : label (t+1) 0 (2*x) = label t 0 x := by
    rw [add_comm t,label_add,zero_add,(halves 1 x).2,(halves 1 x).1]
  have b : label (t+1) 0 (2*x+1) = label t 1 (3*x+2) := by
    rw [add_comm t,label_add,zero_add]
    have e : oddSteps 1 (2*x+1) = 1 := by simp [oddSteps,show (2*x+1)%2=1 by omega]
    have c : orbit shortcut 1 (2*x+1) = 3*x+2 := by
      simp only [orbit,shortcut]; split <;> omega
    rw [e,c]
  rw [vertical,atRisk,meet_label,a,b]

theorem bits_vertical (t : ℕ) : OnBits t (vertical t) := by
  intro x y h
  rw [vertical_eq,vertical_eq]
  apply bits_risk
  rw [pow_succ']
  exact h.mul_left' 2

theorem vertical_bound (h : H^2 ≤ t+1) :
    (H:ℝ)*avg t (vertical t) ≤ 2*pairConstant := by
  have b := pair_bound (show H^2 ≤ 1+t+1 by omega)
  rw [avg_split 1,avg_one] at b
  have e : (fun z => atRisk (1+t) (2^1*z+0)) = vertical t := by
    funext z
    rw [vertical_eq,add_comm 1 t,pow_one,add_zero]
  rw [e] at b
  have q := (avg t).nonneg
    (show ∀ z, 0 ≤ atRisk (1+t) (2^1*z+1) from fun _ => mark_nonneg _)
  linarith! only [b,mul_nonneg (Nat.cast_nonneg (α := ℝ) H) q]

end
end ConjectureLab.Collatz.Synchronization

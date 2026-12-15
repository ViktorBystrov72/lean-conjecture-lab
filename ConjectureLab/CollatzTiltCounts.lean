module

public import ConjectureLab.CollatzTiltRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting either parity along an affine row
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

/-- Use both signs of the deviation from half the number of steps. -/
def tally (o : Bool) (P : Row) (t z : ℕ) :=
  let v := (branch t z P).1 - P.1
  if o then v else t-v

theorem tally_true (P : Row) (t z : ℕ) :
    tally true P t z = oddSteps t (3^P.1*z+P.2) := by simp [tally,branch,label]

theorem tally_false (P : Row) (t z : ℕ) :
    tally false P t z = t-oddSteps t (3^P.1*z+P.2) := by simp [tally,branch,label]

theorem tally_start (o : Bool) (P : Row) :
    tally o P 0 0 = 0 := by cases o <;> simp [tally_true,tally_false,oddSteps]

theorem tally_sum (o : Bool) (P : Row) :
    tally o P 1 0 + tally o P 1 1 = 1 := by
  simp only [tally,branch_step,Nat.add_sub_cancel_left]
  have := parity_sum P
  split <;> omega

theorem tally_succ (o : Bool) (P : Row) (t z i : ℕ) :
    tally o P (t+1) (2^1*z+i) = tally o P 1 i + tally o (branch 1 i P) t z := by
  have l := parity_le P i
  have v := oddSteps_le t (3^(branch 1 i P).1*z+(branch 1 i P).2)
  unfold tally
  rw [Nat.add_comm t,branch_add]
  simp only [branch_step] at v ⊢
  simp only [branch,label]
  split <;> omega

end
end ConjectureLab.Collatz.Tilt

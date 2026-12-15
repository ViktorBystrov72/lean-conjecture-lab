module

public import ConjectureLab.CollatzTiltDigits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Keeping track of the reference even when the two counts cross
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

structure Duo where
  row : Row
  ref : Row

def Duo.see (P : Duo) := sorted P.row P.ref

def Duo.follow (P : Duo) (t z : ℕ) : Duo :=
  ⟨branch t z P.row,branch t z P.ref⟩

def Duo.next (P : Duo) (i : ℕ) := P.follow 1 i

def Duo.alive (P : Duo) := live P.see

theorem seen_order {X Y : Row} (l : X.1 ≤ Y.1) :
    sorted X Y = ⟨X.1,Y.1-X.1,X.2,Y.2⟩ := by
  rw [sorted,ite_eq_left l]

theorem seen_rev {X Y : Row} (l : Y.1 < X.1) :
    sorted X Y = ⟨Y.1,X.1-Y.1,Y.2,X.2⟩ := by
  rw [sorted,ite_eq_right l.not_ge]

variable (P : Duo)

theorem seen_cases :
    P.see.left = P.row ∧ P.see.right = P.ref ∨
    P.see.left = P.ref ∧ P.see.right = P.row := by
  rcases le_or_gt P.row.1 P.ref.1 with l|l
  · left
    simp [Node.left,Node.right,Duo.see,seen_order l,Nat.add_sub_of_le l]
  right
  simp [Node.left,Node.right,Duo.see,seen_rev l,Nat.add_sub_of_le l.le]

theorem alive_eq : P.alive = mark (P.row ≠ P.ref) := by
  rw [Duo.alive,live]
  rcases seen_cases P with h|h
  · rw [h.1,h.2]
  rw [h.1,h.2,ne_comm]

theorem alive_nonneg : 0 ≤ P.alive := live_nonneg _
theorem alive_le : P.alive ≤ 1 := live_le _

theorem alive_risk (t z : ℕ) : (P.follow t z).alive = risk t P.see.left P.see.right z := by
  rw [Duo.see,risk_sorted,alive_eq]
  rfl

theorem alive_next (i : ℕ) : (P.next i).alive ≤ P.alive := by
  rw [alive_eq,alive_eq]
  exact mark_mono (fun h e => h (congrArg (branch 1 i) e))

theorem first_step (t z i : ℕ) :
    P.follow (t+1) (2*z+i) = (P.next i).follow t z := by
  rw [Nat.add_comm t,show 2*z+i=2^1*z+i by simp,Duo.follow,branch_add,branch_add]
  rfl

theorem gap_value : P.see.gap = P.ref.1-P.row.1+(P.row.1-P.ref.1) := by
  rw [Duo.see,sorted]
  split <;> simp only <;> omega

theorem gap_next (i : ℕ) : (P.next i).see.gap ≤ P.see.gap+1 := by
  have := parity_le P.row i
  have := parity_le P.ref i
  rw [gap_value,gap_value,Duo.next,Duo.follow,branch_step,branch_step]
  simp only
  omega

end
end ConjectureLab.Collatz.Tilt

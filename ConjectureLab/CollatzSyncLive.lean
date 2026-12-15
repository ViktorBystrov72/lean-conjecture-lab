module

public import ConjectureLab.CollatzSyncWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact realization of pair survival on every complete binary block
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

def mark (p : Prop) : ℝ := if p then 1 else 0

theorem yes {p : Prop} (h : p) : mark p = 1 := ite_eq_left h
theorem no {p : Prop} (h : ¬p) : mark p = 0 := ite_eq_right h

theorem mark_nonneg (p : Prop) : 0 ≤ mark p := by unfold mark; split <;> norm_num

theorem mark_le (p : Prop) : mark p ≤ 1 := by unfold mark; split <;> norm_num

theorem mark_mono {p q : Prop} (h : p → q) : mark p ≤ mark q := by
  by_cases g : p
  · rw [yes g,yes (h g)]
  rw [no g]
  exact mark_nonneg _

def live (P : Node) := mark (P.left ≠ P.right)

theorem live_eq (P : Node) : live P = mark (P.gap ≠ 0 ∨ P.x ≠ P.y) := by
  simp [live,Node.left,Node.right]
  congr 1
  exact propext (by tauto)

def risk (t : ℕ) (p q : ℕ × ℕ) (z : ℕ) := mark (branch t z p ≠ branch t z q)

theorem risk_sorted (t z : ℕ) (p q : ℕ × ℕ) :
    risk t (sorted p q).left (sorted p q).right z = risk t p q z := by
  rcases p with ⟨a,x⟩
  rcases q with ⟨b,y⟩
  simp only [sorted,Node.left,Node.right]
  split
  · rename_i h
    simp only [Nat.add_sub_of_le h]
  · rename_i h
    simp only [Nat.add_sub_of_le (by omega : b ≤ a)]
    unfold risk
    rw [ne_comm]

theorem walk_live (P : Node) (t : ℕ) :
    walk t P live = avg t (risk t P.left P.right) := by
  induction t generalizing P with
  | zero => simp [walk_zero,avg_zero,risk,live,branch,label,orbit,oddSteps]
  | succ t ih =>
    have e (i z : ℕ) :
        risk t (P.child i).left (P.child i).right z = risk (1+t) P.left P.right (2^1*z+i) := by
      rw [Node.child,risk_sorted,risk,risk,branch_add,branch_add]
    rw [walk_succ,ih,ih,Nat.add_comm t 1,avg_split 1,avg_one]
    simp_rw [fun i => funext (e i)]

theorem live_nonneg (P : Node) : 0 ≤ live P := mark_nonneg _

theorem live_le (P : Node) : live P ≤ 1 := mark_le _

theorem move_live (P : Node) : move live P ≤ live P := by
  by_cases h : P.left = P.right
  · have e : walk 1 P live = 0 := by
      rw [walk_live,h]
      rw [show risk 1 P.right P.right = fun _ => 0 from funext fun z => no (by simp),avg_const]
    exact e.le.trans (live_nonneg P)
  rw [live,yes h]
  unfold move
  linarith [live_le (P.child 0),live_le (P.child 1)]

end
end ConjectureLab.Collatz.Synchronization

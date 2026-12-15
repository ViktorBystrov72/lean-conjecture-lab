module

public import ConjectureLab.CollatzSyncRescue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Telescoping the mass near the absorbing state
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

theorem live_anti (P : Node) : Antitone (fun t => walk t P live) := by
  apply antitone_nat_of_succ_le
  intro t
  rw [← walk_move]
  exact (walk t P).mono move_live

theorem live_bound (P : Node) (t : ℕ) : walk t P live ≤ live P :=
  live_anti P (Nat.zero_le _)

theorem saving (b : m < 2^k) (P : Node) :
    near m P ≤ 2^(3*k)*(live P-walk (3*k) P live) := by
  unfold near
  by_cases h : P.gap = 0 ∧ P.x ≠ P.y ∧ P.x ≤ P.y+m ∧ P.y ≤ P.x+m
  · rw [yes h,live_eq,yes (Or.inr h.2.1),walk_live,Node.left,Node.right,h.1,add_zero]
    exact rescue (Fusion.equal_count _ h.2.2.1 h.2.2.2 b)
  rw [no h]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (live_bound _ _))

theorem live_telescope (P : Node) (t n : ℕ) :
    spent t P live - spent t P (fun Q => walk n Q live) ≤ n := by
  induction n with
  | zero => simp [walk_zero]
  | succ n ih =>
    have h := flow P (fun Q => walk n Q live) t
    have e : move (fun Q => walk n Q live) = fun Q => walk (n+1) Q live := rfl
    rw [e,walk_add] at h
    push_cast
    linarith only [h,ih,live_bound P n,live_le P,(walk (t+n) P).nonneg live_nonneg]

theorem near_bound (b : m < 2^k) (P : Node) (t : ℕ) :
    spent t P (near m) ≤ 2^(3*k)*(3*k:ℝ) := by
  have h := (spent t P).mono (saving b)
  rw [Mass.scale,Mass.minus] at h
  have g := live_telescope P t (3*k)
  push_cast at g
  exact h.trans (mul_le_mul_of_nonneg_left g (by positivity))

end
end ConjectureLab.Collatz.Synchronization

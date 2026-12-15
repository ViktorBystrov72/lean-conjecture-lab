module

public import ConjectureLab.CollatzSyncNode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite averages and the occupation identity for the pair process
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

abbrev Test := Node → ℝ

def point (P : Node) : Mass Node where
  val f := f P
  plus _ _ := rfl
  scale _ _ := rfl
  mono h := h P

def half (A B : Mass Node) : Mass Node where
  val f := (A f+B f)/2
  plus _ _ := by rw [A.plus,B.plus]; ring
  scale _ _ := by rw [A.scale,B.scale]; ring
  mono h := by linarith only [A.mono h,B.mono h]

def walk : ℕ → Node → Mass Node
  | 0, P => point P
  | t+1, P => half (walk t (P.child 0)) (walk t (P.child 1))

def move (f : Test) (P : Node) := (f (P.child 0)+f (P.child 1))/2

def spent (t : ℕ) (P : Node) := collect (range t) (fun i => walk i P)

variable (P : Node) (f : Test)

theorem walk_zero : walk 0 P f = f P := rfl

theorem walk_succ (t : ℕ) : walk (t+1) P f =
    (walk t (P.child 0) f + walk t (P.child 1) f)/2 := rfl

theorem walk_move (t : ℕ) : walk t P (move f) = walk (t+1) P f := by
  induction t generalizing P with
  | zero => rfl
  | succ t ih => rw [walk_succ,ih,ih,walk_succ P f (t+1)]

theorem walk_const (t : ℕ) (r : ℝ) : walk t P (fun _ => r) = r := by
  induction t generalizing P with
  | zero => rfl
  | succ t ih => rw [walk_succ,ih,ih]; ring

theorem walk_add (t s : ℕ) :
    walk t P (fun Q => walk s Q f) = walk (t+s) P f := by
  induction t generalizing P with
  | zero => rw [zero_add,walk_zero]
  | succ t ih => rw [walk_succ,ih,ih,Nat.succ_add,walk_succ P f]

theorem spent_eq (t : ℕ) : spent t P f = ∑ i ∈ range t, walk i P f := rfl

theorem flow (t : ℕ) :
    spent t P (move f) + f P = spent t P f + walk t P f := by
  simp only [spent_eq,walk_move]
  have e := sum_range_succ (fun s => walk s P f) t
  rwa [sum_range_succ',walk_zero] at e

theorem spent_step (t : ℕ) : spent (t+1) P f = spent t P f + walk t P f := by
  rw [spent_eq,sum_range_succ,spent_eq]

end
end ConjectureLab.Collatz.Synchronization

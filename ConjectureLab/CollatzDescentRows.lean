module

public import ConjectureLab.CollatzDescentSuffix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An integer dynamic program for the untested blocks

At prefix length k keep one entry per possible odd count d.
The entry counts continuations of length n, including the
condition that the current slope is at least one.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

def rowEntry (row : List ℕ) (d : ℕ) := row[d]?.getD 0

def rows : ℕ → ℕ → List ℕ
  | 0, k => (List.range (k+1)).map fun d => if live k d then 1 else 0
  | n+1, k =>
    let v := rows n (k+1)
    (List.range (k+1)).map fun d =>
      if live k d then rowEntry v d + rowEntry v (d+1) else 0

def pathCount (j : ℕ) := rowEntry (rows j 0) 0

theorem row_map (f : ℕ → ℕ) (h : d ≤ k) :
    rowEntry ((List.range (k+1)).map f) d = f d := by
  have a : d < (List.range (k+1)).length := by simpa using Nat.lt_succ_of_le h
  rw [rowEntry,List.getElem?_map,List.getElem?_eq_getElem a,List.getElem_range]
  rfl

theorem row_spec (n : ℕ) (h : d ≤ k) :
    (rowEntry (rows n k) d:ℝ) = completions (heightSlope k d) n := by
  induction n generalizing d k with
  | zero =>
    rw [rows,row_map _ h,completions_zero,mark]
    simp only [heightSlope_ok]
    split <;> norm_num
  | succ n ih =>
    rw [rows]
    rw [row_map _ h]
    split
    · rename_i p
      rw [Nat.cast_add,ih (h.trans (Nat.le_succ k)),ih (Nat.succ_le_succ h),
        completions_next ((heightSlope_ok k d).mpr p),
        (heightSlope_children k d).1,(heightSlope_children k d).2]
    rename_i p
    have b := lt_of_not_ge (mt (heightSlope_ok k d).mp p)
    rw [completions_bad (heightSlope_pos k d).le b,Nat.cast_zero]

theorem pathCount_eq (j : ℕ) : (pathCount j:ℝ) = count j := by
  rw [pathCount,row_spec _ le_rfl,show heightSlope 0 0 = 1 by simp [heightSlope],completions_one]

theorem pathCount_card (j : ℕ) : pathCount j = (pending j (2^j)).card := by
  exact_mod_cast (pathCount_eq j).trans (pending_card (le_refl (2^j))).symm

end
end Descent
end ConjectureLab.Collatz

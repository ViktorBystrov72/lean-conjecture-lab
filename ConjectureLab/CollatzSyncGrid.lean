module

public import ConjectureLab.CollatzSyncCell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting the allowed labels in one row of the comparison grid
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

def cell (s k x : ℕ) := 3^k*x/2^s

def row (t s x : ℕ) := ∑ k ∈ range (s+1), links (t-s) (cell s k x)

def base (t s x : ℕ) := label (t-s) 0 (x/2^s)

theorem next_cell (s k x : ℕ) :
    3*cell s k x ≤ cell s (k+1) x ∧ cell s (k+1) x ≤ 3*cell s k x+2 := by
  have p := Nat.two_pow_pos s
  rw [cell,cell,pow_succ',mul_assoc]
  constructor
  · rw [Nat.le_div_iff_mul_le p, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  · have l := Nat.lt_div_mul_add (a := 3^k*x) p
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul p]
    rw [Nat.succ_eq_add_one]
    linarith only [l]

theorem relabel (h : label t a x = label t b y) (d : ℕ) :
    label t (d+a) x = label t (d+b) y := by
  simp only [label,Prod.mk.injEq] at *
  exact ⟨by omega,h.2⟩

theorem Sound.horizontal (h : Sound t x) (k : ℕ) (l : i ≤ 128) :
    label t k x = label t k (x+i) := by
  induction i with
  | zero => rw [add_zero]
  | succ i ih =>
    refine (ih (by omega)).trans ?_
    have g := relabel (meet_label.mp (h.2.1 i l)) k
    rwa [add_zero,add_assoc] at g

theorem Sound.next (h : Sound t x) (k : ℕ) (a : 3*x ≤ y) (b : y ≤ 3*x+2) :
    label t k x = label t (k+1) y := by
  have e := relabel h.1 k
  rw [add_zero] at e
  have c := relabel (meet_label.mp h.2.2.1) (k+1)
  have d := relabel (meet_label.mp h.2.2.2) (k+1)
  rw [add_zero] at c d
  rcases (by omega : y=3*x ∨ y=3*x+1 ∨ y=3*x+2) with rfl|rfl|rfl
  · exact e.trans (c.trans d).symm
  · exact e.trans d.symm
  exact e

theorem row_nonneg (t s x : ℕ) : 0 ≤ row t s x := sum_nonneg fun _ _ => links_nonneg _ _

theorem row_lt (h : row t s x < 1) (b : k ≤ s) : Sound (t-s) (cell s k x) :=
  links_lt ((single_le_sum (f := fun j => links (t-s) (cell s j x))
    (fun _ _ => links_nonneg _ _) (mem_range.mpr (Nat.lt_succ_of_le b))).trans_lt h)

end
end ConjectureLab.Collatz.Synchronization

module

public import ConjectureLab.CollatzSyncGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relating the outputs of different comparison times
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

def chain (t s x : ℕ) := links (t-s) (cell s 0 x)

theorem row_base (h : row t s x < 1) (b : k ≤ s) :
    base t s x = label (t-s) k (cell s k x) := by
  induction k with
  | zero => simp [base,cell]
  | succ k ih =>
    obtain ⟨a,c⟩ := next_cell s k x
    exact (ih (by omega)).trans ((row_lt h (by omega : k ≤ s)).next k a c)

theorem base_step (b : s < t) (h : chain t (s+1) x < 1) :
    base t s x = base t (s+1) x := by
  let z := x/2^s
  have e : x/2^(s+1) = z/2 := by rw [pow_succ,← Nat.div_div_eq_div_mul]
  have g := (links_lt h).1
  rw [cell,pow_zero,one_mul,e] at g
  rw [base,base,e,show t-s = 1+(t-(s+1)) by omega,label_add,zero_add]
  change label _ (oddSteps 1 z) (shortcut z) = _
  by_cases v : z%2=0
  · simp [oddSteps,v,shortcut]
  have l : shortcut z = 3*(z/2)+2 := by rw [shortcut,ite_eq_right v]; omega
  simp only [oddSteps,v,ite_false,zero_add,l]
  exact g.symm

theorem same_base (b : s ≤ n) (l : n ≤ t)
    (h : ∀ j, s < j → j ≤ n → chain t j x < 1) : base t s x = base t n x := by
  induction n with
  | zero => rw [show s=0 by omega]
  | succ n ih =>
    rcases b.eq_or_lt with e|e
    · rw [e]
    exact (ih (by omega) (by omega) (fun j a c => h j a (by omega))).trans
      (base_step l (h _ e le_rfl))

theorem row_hit (h : row t s x < 1) (b : s ≤ t)
    (a : orbit shortcut s (x+i) ≤ cell s (oddSteps s (x+i)) x+128) :
    base t s x = label t 0 (x+i) := by
  let k := oddSteps s (x+i)
  have l : cell s k x ≤ orbit shortcut s (x+i) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos s)
    exact (Nat.mul_div_le _ _).trans ((Nat.mul_le_mul_left (3^k) (Nat.le_add_right x i)).trans
      (shortcut_envelope s (x+i)).1)
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le l
  have u : k ≤ s := oddSteps_le _ _
  change _ ≤ cell s k x+128 at a
  have r := (row_lt h u).horizontal k (by omega : d ≤ 128)
  rw [← e] at r
  have v := label_add s (t-s) 0 (x+i)
  rw [Nat.add_sub_of_le b,zero_add] at v
  exact ((row_base h u).trans r).trans v.symm

end
end ConjectureLab.Collatz.Synchronization

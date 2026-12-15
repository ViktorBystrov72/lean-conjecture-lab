module

public import ConjectureLab.CollatzMismatchOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A formula for the ternary rank at every index of the permutation
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

theorem arc_balance (p u q v j : ℕ) :
    arc p u q v j + ((j*v:ℕ):ℝ)*log 3 =
      slot p q j * log 2 + ((j*q/p*u:ℕ):ℝ)*log 3 := by
  have c : (slot p q j:ℝ)+p*((j*q/p:ℕ):ℝ) = j*q := by
    exact_mod_cast Nat.mod_add_div (j*q) p
  rw [arc,gap,gap,Nat.cast_mul,Nat.cast_mul]
  linarith only [congrArg (fun x : ℝ => x*log 2) c]

theorem wraps (h : Neighbor p u q v) (a : j < p) : j*q/p*u ≤ j*v := by
  by_contra! l
  have g : ((j*v:ℕ):ℝ)+1 ≤ ((j*q/p*u:ℕ):ℝ) := by exact_mod_cast l
  have f := mul_le_mul_of_nonneg_right g (log_nonneg (by norm_num : (1:ℝ) ≤ 3))
  have c := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (slot p q j))
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  linarith only [arc_balance p u q v j,(arc_range h a).2,f,c]

theorem arc_formula (h : Neighbor p u q v) (a : j < p) :
    arc p u q v j = gap (slot p q j) (j*v-j*q/p*u) := by
  rw [gap,Nat.cast_sub (wraps h a)]
  linarith only [arc_balance p u q v j]

theorem slot_rank (h : Neighbor p u q v) (a : j < p) :
    rank (slot p q j) = j*v-j*q/p*u := by
  rw [Palindrome.rank_iff]
  have l := arc_range h a
  rw [arc_formula h a] at l
  exact l

theorem arc_eq (h : Neighbor p u q v) (a : j < p) :
    arc p u q v j = residue (slot p q j) := by
  rw [arc_formula h a,Palindrome.residue,slot_rank h a]
  rfl

theorem ordered (h : Neighbor p u q v) (a : i < j) (b : j < p) :
    residue (slot p q i) < residue (slot p q j) := by
  rw [← arc_eq h (a.trans b),← arc_eq h b]
  exact arc_mono h a

end
end ConjectureLab.Collatz.Mismatch

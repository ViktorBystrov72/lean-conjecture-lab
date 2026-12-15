module

public import ConjectureLab.CollatzMismatchSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The q-step permutation lists the power residues in increasing order
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

def slot (p q j : ℕ) := j*q%p

def arc (p u q v j : ℕ) : ℝ :=
  j*gap q v - ((j*q/p : ℕ) : ℝ)*gap p u

theorem turn (h : Neighbor p u q v) (j : ℕ) :
    (j+1)*q/p ≤ j*q/p+1 := by
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (h.pos.trans h.short)]
  have := Nat.lt_div_mul_add (a:=j*q) (h.pos.trans h.short)
  have := h.short
  rw [add_mul,one_mul,Nat.succ_eq_add_one,add_mul,add_mul,one_mul]
  omega

theorem arc_mono (h : Neighbor p u q v) : StrictMono (arc p u q v) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have e : (((j+1)*q/p : ℕ):ℝ) ≤ ((j*q/p:ℕ):ℝ)+1 := by exact_mod_cast turn h j
  rw [arc,arc,Nat.cast_add,Nat.cast_one]
  linarith only [h.larger,mul_le_mul_of_nonneg_right e (good h.recd).le]

theorem arc_zero (p u q v : ℕ) : arc p u q v 0 = 0 := by simp [arc]

theorem arc_full (h : Neighbor p u q v) : arc p u q v p = log 3 := by
  rw [arc,Nat.mul_div_cancel_left q (h.pos.trans h.short),h.log_det]

theorem arc_range (h : Neighbor p u q v) (a : j < p) :
    0 ≤ arc p u q v j ∧ arc p u q v j < log 3 :=
  ⟨(arc_zero p u q v).symm.le.trans ((arc_mono h).monotone (Nat.zero_le j)),
    ((arc_mono h) a).trans_eq (arc_full h)⟩

theorem slot_inverse (h : Neighbor p u q v) (l : i < p) : slot p q (i*u%p) = i := by
  change i*u%p*q%p = i
  rw [Nat.mul_mod (i*u%p),Nat.mod_mod,← Nat.mul_mod,mul_assoc,h.det,mul_add,mul_one,
    mul_left_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt l]

theorem slot_lt (h : Neighbor p u q v) (j : ℕ) : slot p q j < p :=
  Nat.mod_lt _ (h.pos.trans h.short)

end
end ConjectureLab.Collatz.Mismatch

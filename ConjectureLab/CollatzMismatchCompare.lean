module

public import ConjectureLab.CollatzMismatchArc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer comparisons for the phase of a binary multiple
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

theorem rank_lower (a : 0 < x) (i : ℕ) :
    Nat.log 3 x + rank i ≤ Nat.log 3 (2^i*x) := by
  rw [Nat.le_log_iff_pow_le (by decide) (by positivity),pow_add,mul_comm]
  exact Nat.mul_le_mul (Nat.pow_log_le_self 3 (by positivity)) (Nat.pow_log_le_self 3 a.ne')

theorem phase_sum (a : 0 < x) (i : ℕ) :
    phaseOf (2^i*x)+Nat.log 3 (2^i*x)*log 3 =
      phaseOf x+residue i+((Nat.log 3 x+rank i:ℕ):ℝ)*log 3 := by
  rw [scaled a,phaseOf,Palindrome.residue,LogTwoThree.diff,Nat.cast_add]
  ring

theorem phase_le (a : 0 < x) (i : ℕ) : phaseOf (2^i*x) ≤ phaseOf x+residue i := by
  have e := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (rank_lower a i))
    (log_nonneg (by norm_num : (1:ℝ)≤3))
  linarith only [phase_sum a i,e]

theorem compare_phase (a : 0 < x) (i : ℕ) :
    2^i*x < 3^(Nat.log 3 x+rank i+1) ↔ phaseOf x+residue i < log 3 := by
  have e : 2^i*x < 3^(Nat.log 3 x+rank i+1) ↔
      (2:ℝ)^i*x < 3^(Nat.log 3 x+rank i+1) := by norm_cast
  rw [e,← Real.log_lt_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,phaseOf,Palindrome.residue,
    LogTwoThree.diff,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  constructor <;> intro g <;> linarith only [g]

theorem phase_add (a : 0 < x) (e : phaseOf x+residue i < log 3) :
    phaseOf (2^i*x) = phaseOf x+residue i := by
  have l := Nat.log_lt_of_lt_pow (by positivity) ((compare_phase a i).mpr e)
  have f := phase_sum a i
  rw [le_antisymm (Nat.le_of_lt_succ l) (rank_lower a i)] at f
  exact add_right_cancel f

theorem phase_wrap (a : 0 < x) (e : log 3 ≤ phaseOf x+residue i) :
    phaseOf (2^i*x) < phaseOf x := by
  have l := (Nat.le_log_iff_pow_le (by decide : 1<3) (by positivity : 2^i*x ≠ 0)).mpr
    (le_of_not_gt (fun z => e.not_gt ((compare_phase a i).mp z)))
  have d := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr l)
    (log_nonneg (by norm_num : (1:ℝ)≤3))
  rw [Nat.cast_add,Nat.cast_one] at d
  have g : residue i < log 3 := (Palindrome.rank_iff (t:=i) |>.mp rfl).2
  linarith only [phase_sum a i,d,g]

end
end ConjectureLab.Collatz.Mismatch

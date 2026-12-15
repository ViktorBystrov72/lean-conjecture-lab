module

public import ConjectureLab.CollatzDualRead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The corresponding positions in the fixed reference word
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

open Mismatch

def baseline (x w a : ℕ) := Nat.log 2 (3^(Nat.log 3 x+rank w+1+a))

theorem odd_power {b t : ℕ} (p : 0 < t) : 3^b ≠ 2^t := by
  intro e
  have l := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow (n:=b)
  rw [e] at l
  exact Nat.not_even_iff_odd.mpr l (even_two.pow_of_ne_zero p.ne')

theorem baseline_lt (x a : ℕ) (l : 0 < t) :
    baseline x w a < t ↔ Nat.log 3 x+rank w+a < rank t := by
  rw [baseline,Nat.log_lt_iff_lt_pow (by decide) (by positivity),
    lt_iff_le_and_ne,and_iff_left (odd_power l),
    show Nat.log 3 x+rank w+1+a=Nat.log 3 x+rank w+a+1 by omega,
    ← Nat.le_log_iff_pow_le (by decide) (by positivity)]
  rfl

theorem prefix_rank (f : Frame n p x w j k) (l : i ≤ j) :
    rank (w+i) = rank w+ones i x := by
  rw [f.stop.prefix (by omega : w+i < w+j+1),f.stop.prefix (by omega : w < w+j+1),
    ones_add,(halves _ _).1]

theorem compare_before (f : Frame n p x w j k) (l : i ≤ j) (a : ℕ) :
    baseline x w a < w+i ↔ position x a < i := by
  rw [baseline_lt x a (by have := f.shift; omega),prefix_rank f l,position_lt f.positive]
  omega

theorem before (f : Frame n p x w j k) (l : position x a < j) :
    baseline x w a = w+position x a := by
  have c := (compare_before f l.le a).not.mpr (lt_irrefl _)
  have d := (compare_before f l a).mpr (Nat.lt_succ_self _)
  omega

theorem number (f : Frame n p x w j k) : Nat.log 3 x < ones j x := by
  have e : position x 0 < j := f.lower
  simpa only [add_zero] using (position_lt f.positive j 0).mp e

end
end ConjectureLab.Collatz.BinaryReadings

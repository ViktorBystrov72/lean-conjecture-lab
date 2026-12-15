module

public import ConjectureLab.CollatzMismatchShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering the input from the maximizing index and its ternary scale
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

theorem Peak.unwrapped (f : Peak x p w) (a : 0 < x) :
    phaseOf x+residue w < log 3 := by
  have g := f.best 0 (by have := f.index; omega)
  rw [pow_zero,one_mul] at g
  exact lt_of_not_ge fun c => g.not_gt (phase_wrap a c)

theorem Peak.place (f : Peak x p w) (a : 0 < x) :
    Nat.log 3 (2^w*x) = Nat.log 3 x+rank w := by
  have v := Nat.log_lt_of_lt_pow (by positivity) ((compare_phase a w).mpr (f.unwrapped a))
  exact le_antisymm (Nat.le_of_lt_succ v) (rank_lower a w)

def ceiling (x w : ℕ) := 3^(Nat.log 3 x+rank w+1)

theorem Peak.close (f : Peak x p w) (h : Schedule n p u q v) (a : 0 < x) :
    2^w*x < ceiling x w ∧ 3*(2*n+1)*ceiling x w ≤ (3*(2*n+1)+1)*2^w*x := by
  have c := (compare_phase a w).mpr (f.unwrapped a)
  refine ⟨c,?_⟩
  have t := f.high a h.pair
  rw [phaseOf,gap,f.place a] at t
  have e : ceiling x w*3^v ≤ 2^w*x*2^q := by
    have l : (3:ℝ)^(Nat.log 3 x+rank w+1)*3^v ≤ ((2^w*x:ℕ):ℝ)*2^q := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),log_mul (by positivity)
        (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,
        Nat.cast_add,Nat.cast_one]
      linarith only [t]
    unfold ceiling
    exact_mod_cast l
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 3^v)
  linarith only [Nat.mul_le_mul_left (3*(2*n+1)) e,Nat.mul_le_mul_left (2^w*x) h.first.near.2]

theorem Peak.precision (f : Peak x p w) (h : Schedule n p u q v) (a : 0 < x)
    (l : x ≤ n) : 6*ceiling x w < 2^w*(6*x+1) := by
  have g := Nat.mul_le_mul_left (2^w) l
  apply Nat.lt_of_mul_lt_mul_left (a:=3*(2*n+1))
  linarith only [(f.close h a).2,g,show 0 < 2^w by positivity]

theorem Peak.decode (f : Peak x p w) (h : Schedule n p u q v) (a : 0 < x)
    (l : x ≤ n) : ceiling x w / 2^w = x := by
  have g := f.precision h a l
  apply Nat.eq_of_le_of_lt_succ
  · rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact (f.close h a).1.le
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  linarith only [g,show 0 < 2^w by positivity]

theorem same_input (h : Schedule n p u q v) (a : 0 < x) (b : 0 < y)
    (l : x ≤ n) (d : y ≤ n) (f : Peak x p w) (g : Peak y p w)
    (e : Nat.log 3 x = Nat.log 3 y) : x=y := by
  have t : ceiling x w = ceiling y w := by rw [ceiling,e,ceiling]
  exact (f.decode h a l).symm.trans (by rw [t,g.decode h b d])

end
end ConjectureLab.Collatz.Mismatch

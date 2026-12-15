module

public import ConjectureLab.CollatzMismatchPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first odd input pays for the two neighboring gaps
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

open ResidueBounds

theorem charge (o : x % 2 = 1) :
    1 ≤ (3*(x:ℝ)+1)*errorTerm 1 x := by
  have p : 0 < x := by omega
  have e : 2*shortcut x = 3*x+1 := by
    rw [shortcut,ite_eq_right (by omega)]
    omega
  have v : 0 < shortcut x := by omega
  have g : (2:ℝ)*shortcut x = 3*x+1 := by exact_mod_cast e
  have l : 1 - (3*(x:ℝ))/(2*shortcut x) ≤ errorTerm 1 x := by
    have f := one_sub_inv_le_log_of_pos (by positivity : (0:ℝ)<2*shortcut x/(3*x))
    rw [inv_div,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)] at f
    rw [Joint.error_gap,gap,show orbit shortcut 1 x = shortcut x by rfl,
      show oddSteps 1 x = 1 by simp [oddSteps,o],Nat.cast_one]
    linarith only [f]
  rw [g] at l
  have t := mul_le_mul_of_nonneg_left l (by positivity : (0:ℝ) ≤ 3*x+1)
  rw [mul_sub,mul_div_cancel₀ _ (by positivity)] at t
  linarith only [t]

theorem cheap (h : Markers.Near m q v) : 3*(m:ℝ)*gap q v ≤ 1 := by
  have f := Markers.gap_log h.1
  change |gap q v| * (3:ℝ)^v ≤ Markers.gap q v at f
  rw [abs_of_pos (positive.mpr h.1),Markers.gap,Nat.cast_sub h.1.le] at f
  push_cast at f
  have g : 3*(m:ℝ)*2^q ≤ (3*m+1)*3^v := by exact_mod_cast h.2
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<3^v)
  linarith only [mul_le_mul_of_nonneg_left f (by positivity : (0:ℝ) ≤ 3*m),g]

theorem Schedule.paid (h : Schedule n p u q v) (o : x%2=1) (a : x ≤ n) :
    gap p u + gap q v < errorTerm 1 x := by
  have g := cheap h.first.near
  push_cast at g
  have l : (3:ℝ)*x+1+(3*x+1) ≤ 3*(2*n+1) := by
    linarith only [show (x:ℝ) ≤ n by exact_mod_cast a]
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ)≤3*x+1)
  linarith only [charge o,g,mul_le_mul_of_nonneg_right l h.pair.good.le,
    mul_lt_mul_of_pos_left h.pair.larger (by positivity : (0:ℝ)<3*x+1)]

end
end ConjectureLab.Collatz.Mismatch

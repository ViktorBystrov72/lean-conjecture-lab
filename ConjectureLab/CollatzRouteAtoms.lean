module

public import ConjectureLab.CollatzRouteVariance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An individual mass bound for typical inverse words
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Routing Real

variable {d r s z u D B T : ℕ}

theorem rate :
    log (2047/2048) + log 2 / 165 - log 2047 / 2050 ≤ -1/200000 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2047/2048)
  have g := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2048/2047)
  rw [log_div (by norm_num) (by norm_num),show (2048:ℝ)=2^11 by norm_num,
    log_pow] at g
  norm_num only [Nat.cast_ofNat] at g
  linarith only [g,h,log_two_lt_d9]

theorem typical_log (w : Word n) (p : n ≤ 2050*rare w) :
    log (mass w) + ((n/165:ℕ):ℝ)*log 2 ≤ -(n:ℝ)/200000 := by
  have q : (n:ℝ) ≤ 2050*rare w := by exact_mod_cast p
  have g : 165*((n/165:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 165
  rw [log_mass]
  linarith only [mul_le_mul_of_nonneg_right q (log_nonneg (by norm_num : (1:ℝ) ≤ 2047)),
    mul_le_mul_of_nonneg_right g (log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
    mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg (α := ℝ) n)]

theorem typical_mass (w : Word n) (p : n ≤ 2050*rare w) (l : 200000000000 ≤ n) :
    mass w * 2^(n/165+2) ≤ 1/159363 := by
  have a := mass_pos w
  have h : (200000000000:ℝ) ≤ n := by exact_mod_cast l
  rw [le_div_iff₀ (by norm_num)]
  apply (log_le_log_iff (by positivity) (by norm_num)).mp
  rw [log_one,log_mul (by positivity) (by norm_num),log_mul a.ne' (by positivity),log_pow,
    Nat.cast_add,Nat.cast_ofNat]
  linarith only [h,typical_log w p,log_two_lt_d9,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 159363)]

end
end ConjectureLab.Collatz.Route

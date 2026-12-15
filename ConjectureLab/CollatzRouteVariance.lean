module

public import ConjectureLab.CollatzRouteThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The frequency of the rare label in a biased inverse word
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Routing Real

variable {d r s z u D B T : ℕ}

def rare : {n : ℕ} → Word n → ℕ
  | 0, _ => 0
  | _+1, w => rare (Fin.tail w) + if w 0 then 1 else 0

def excess (w : Word n) := 2048*(rare w:ℝ) - n

theorem variance (n : ℕ) : avg n (fun w => excess w ^ 2) = 2047*n := by
  induction n with
  | zero => simp [avg_zero,excess,rare]
  | succ n ih =>
    rw [avg_next]
    have step (w : Word n) :
        ((excess (n := n+1) (Fin.cons true w))^2 +
          2047*(excess (n := n+1) (Fin.cons false w))^2)/2048 = excess w^2+2047 := by
      simp [excess,rare]
      ring
    simp_rw [step]
    rw [avg_add,avg_const,ih]
    push_cast
    ring

theorem mass_pos (w : Word n) : 0 < mass w := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass]
    exact mul_pos (by split <;> norm_num) (ih _)

theorem log_mass (w : Word n) :
    log (mass w) = n*log (2047/2048) - rare w*log 2047 := by
  induction n with
  | zero => simp [mass,rare]
  | succ n ih =>
    rw [mass,log_mul (by split <;> norm_num) (mass_pos _).ne',ih,rare]
    cases h : w 0 <;> simp [log_div (by norm_num : (2047:ℝ) ≠ 0) (by norm_num : (2048:ℝ) ≠ 0)]
    all_goals ring

end
end ConjectureLab.Collatz.Route

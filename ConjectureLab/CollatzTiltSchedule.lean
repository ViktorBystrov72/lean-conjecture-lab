module

public import ConjectureLab.CollatzTiltTimed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Budget for j plus one rounds with reduction factor j to the power j
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

def time (n j : ℕ) := n*j^(17*j)
def largest (n j : ℕ) := reach (j^4) (j*n) (j+1)
def longest (n j : ℕ) := duration (j^4) (j^j) (largest n j)

theorem largest_eq (n j : ℕ) : largest n j = n*j^(12*j+13) := by
  unfold largest reach
  rw [← pow_mul,← pow_mul,mul_comm j n,mul_assoc,← pow_succ']
  congr 2
  ring

theorem longest_eq (n j : ℕ) : longest n j = n*j^(16*j+21) := by
  unfold longest duration spread
  rw [largest_eq,← pow_mul,← pow_mul,mul_assoc,← pow_add,mul_assoc,← pow_add]
  congr 2
  ring

theorem time_lower (p : 1 ≤ j) (n : ℕ) : n ≤ time n j :=
  Nat.le_mul_of_pos_right _ (pow_pos p _)

theorem schedule (p : 1000 ≤ j) (n : ℕ) :
    300*largest n j + longest n j ≤ time n j ∧
    200*n + (j+1)*longest n j ≤ time n j := by
  have h : 0 < j := by omega
  have g : n ≤ largest n j := by
    rw [largest_eq]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have f : largest n j ≤ longest n j := by
    rw [largest_eq,longest_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (by omega))
  have d : (j+201)*longest n j ≤ time n j := by
    have a : j+201 ≤ j^2 := by nlinarith only [p]
    refine (Nat.mul_le_mul_right _ a).trans ?_
    rw [longest_eq,mul_left_comm,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (by omega))
  have c := Nat.mul_le_mul_right (longest n j) p
  rw [add_mul] at d
  rw [add_mul]
  omega

end
end ConjectureLab.Collatz.Tilt

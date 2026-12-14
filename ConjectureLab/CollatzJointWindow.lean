module

public import ConjectureLab.CollatzJointArrival
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# An exact binary length from an integer ratio
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Joint

noncomputable section

open Finset Filter Savings InverseMass Real ResidueBounds

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Periods

/-- Bit length of the quotient of A-1 by B. -/
def lengthOf (A B : ℕ) := Nat.clog 2 ((A-1)/B + 1)

theorem read_length (p : 0 < a) (q : 0 < b)
    (l : a ≤ 2^t*b) (h : 2^t*b < 2*a) : lengthOf a b = t := by
  let n := (a-1)/b + 1
  have f : n ≤ 2^t := (Nat.div_lt_iff_lt_mul q).mpr (by omega)
  have g : a ≤ n*b := by
    have w := (Nat.div_lt_iff_lt_mul q).mp (Nat.lt_succ_self ((a-1)/b))
    change a-1 < n*b at w
    omega
  have v : 2^t < 2*n := lt_of_mul_lt_mul_right' (a:=b) (by
    rw [mul_assoc]
    exact h.trans_le (Nat.mul_le_mul_left 2 g))
  have z := slot_unique (x:=n) (d:=0) (t:=t) (by simpa) (by simpa)
  simpa only [lengthOf,n,slot,pow_zero,mul_one] using z

theorem ratio_interval (p : 0 < a) (q : 0 < b)
    (l : 0 ≤ log b + gap t d - log a)
    (h : log b + gap t d - log a < log 2) :
    a*3^d ≤ 2^t*b ∧ 2^t*b < 2*(a*3^d) := by
  unfold gap at l h
  have r : (a:ℝ)*3^d ≤ 2^t*b := by
    rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow]
    linarith only [l]
  have s : (2:ℝ)^t*b < 2*(a*3^d) := by
    rw [← log_lt_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow]
    linarith only [h]
  exact_mod_cast And.intro r s

theorem ratio_clocks (p : 0 < a) (q : 0 < b)
    (l : 0 ≤ log b + gap t d - log a)
    (h : log b + gap t d - log a < log 2) :
    lengthOf (a*3^d) b = t ∧ lengthOf (a*6^d) b = t+d := by
  obtain ⟨r,s⟩ := ratio_interval p q l h
  refine ⟨read_length (by positivity) q r s,read_length (by positivity) q ?_ ?_⟩
  · rw [show (6:ℕ)=3*2 by decide,mul_pow,← mul_assoc,pow_add,mul_right_comm (2^t)]
    exact Nat.mul_le_mul_right _ r
  rw [show (6:ℕ)=3*2 by decide,mul_pow,← mul_assoc a,← mul_assoc,pow_add,
    mul_right_comm (2^t)]
  exact Nat.mul_lt_mul_of_pos_right s (by positivity)

end
end Joint
end ConjectureLab.Collatz

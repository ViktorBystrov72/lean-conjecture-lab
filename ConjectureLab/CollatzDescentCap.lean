module

public import ConjectureLab.CollatzDescentCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The marker bound fits inside a binary block

The uniform logarithm bound takes over at length 128.
Below that point the sharper finite estimate suffices from
length 16 on. The remaining comparisons use exact integers.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

open Markers

theorem growth_step {M N : ℕ} (a : 0 < N) (h : N ≤ k)
    (b : (N+1)^d ≤ M*N^d) : (k+1)^d ≤ M*k^d := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := d) a)
  rw [← mul_pow]
  have f : N*(k+1) ≤ (N+1)*k := by rw [mul_add,add_mul]; omega
  refine (Nat.pow_le_pow_left f d).trans ?_
  rw [mul_pow]
  exact (Nat.mul_le_mul_right _ b).trans_eq (by ring)

theorem large_length (h : 128 ≤ k) : 6*k^16 < 2^k := by
  induction k,h using Nat.le_induction with
  | base => decide +kernel
  | succ k h ih =>
    have a := growth_step (M := 2) (d := 16) (by decide) h (by decide +kernel)
    rw [pow_succ (2:ℕ) k,mul_comm (2^k) 2]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 6 a)
      (by rw [mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left ih (by decide))

theorem medium_length (h : 16 ≤ k) : 33*k^5 < (2^k)^2 := by
  induction k,h using Nat.le_induction with
  | base => decide +kernel
  | succ k h ih =>
    have a := growth_step (M := 4) (d := 5) (by decide) h (by decide)
    rw [pow_succ (2:ℕ) k,mul_pow,mul_comm _ (2^2)]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 33 a)
      (by rw [mul_left_comm]; exact Nat.mul_lt_mul_of_pos_left ih (by decide))

theorem cap_lt (h : 3^d < 2^k) : cap k d < 2^k := by
  rcases le_or_gt 128 k with a|a
  · exact (cap_bound h).trans_lt (large_length a)
  rcases le_or_gt 16 k with b|b
  · have c := finite_cap h (a.trans (by decide +kernel))
    by_contra! l
    exact (medium_length b).not_ge ((Nat.pow_le_pow_left l 2).trans c)
  have z : ∀ i j : Fin 16, 3^j.val < 2^i.val → cap i.val j.val < 2^i.val := by
    decide +kernel
  exact z ⟨k,b⟩ ⟨d,(binary_longer h).trans b⟩ h

end
end Descent
end ConjectureLab.Collatz

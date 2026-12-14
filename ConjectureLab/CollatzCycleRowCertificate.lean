module

public import ConjectureLab.CollatzCycleRowHigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A lower bound using only integer powers

At a depth d in the interval forced by a cycle, d^15 times
the sixteenth power of the row cannot be arbitrarily small.
The finite logarithm certificate gives a different test with
exponents three and five.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CycleRows
open Finset

noncomputable section

open OddMass InverseMass Partners Periods Filter

variable {x y z n m i j t d k r b u p : ℕ}

def score (C : ℝ) (d : ℕ) := 16*(C*row d)^16*d^15

def finiteScore (C : ℝ) (d : ℕ) := 289*(C*row d)^5*d^3

theorem score_le {C : ℝ} (pd : 0 < d) (a : d ≤ 16*p^16)
    (b : (p:ℝ) ≤ C*d*row d) : 1 ≤ score C d := by
  have r : (d:ℝ) ≤ 16*(p:ℝ)^16 := by exact_mod_cast a
  have q := r.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) b 16) (by norm_num))
  apply le_of_mul_le_mul_right _ (by exact_mod_cast pd : (0:ℝ) < d)
  rw [one_mul,score]
  exact q.trans_eq (by ring)

theorem finite_score_le {C : ℝ} (pd : 0 < d) (a : d^2 ≤ 289*p^5)
    (b : (p:ℝ) ≤ C*d*row d) : 1 ≤ finiteScore C d := by
  have r : (d:ℝ)^2 ≤ 289*(p:ℝ)^5 := by exact_mod_cast a
  have q := r.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) b 5) (by norm_num))
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (d:ℝ)^2)
  rw [one_mul,finiteScore]
  exact q.trans_eq (by ring)

theorem in_band (h : Periods.Lap n p) (b : band p (oddSteps p n) d) :
    1 ≤ score (4*Real.exp 268) d :=
  score_le (b.pos h.odd_pos h.positive) (b.1.trans (depth_le h)) (common_bound h b)

theorem in_narrow_band (h : Periods.Lap n p) (b : band p (oddSteps p n) d)
    (a : gap p (oddSteps p n) ≤ 1) : 1 ≤ score 32 d :=
  score_le (b.pos h.odd_pos h.positive) (b.1.trans (depth_le h)) (narrow_bound h b a)

set_option exponentiation.threshold 3000 in
theorem in_finite_band (h : Periods.Lap n p) (b : band p (oddSteps p n) d)
    (hi : p < 2^2049) : 1 ≤ finiteScore (4*Real.exp 268) d :=
  finite_score_le (b.pos h.odd_pos h.positive)
    ((Nat.pow_le_pow_left b.1 2).trans (depth_finite h hi)) (common_bound h b)

set_option exponentiation.threshold 3000 in
theorem in_narrow_finite_band (h : Periods.Lap n p) (b : band p (oddSteps p n) d)
    (hi : p < 2^2049) (a : gap p (oddSteps p n) ≤ 1) : 1 ≤ finiteScore 32 d :=
  finite_score_le (b.pos h.odd_pos h.positive)
    ((Nat.pow_le_pow_left b.1 2).trans (depth_finite h hi)) (narrow_bound h b a)

end
end CycleRows
end ConjectureLab.Collatz

module

public import ConjectureLab.CollatzPeakIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A uniform power bound for the sum of the normalized maxima

We use the quadratic time budget for intervals. Its product with
the harmonic bound costs at most five more units of the same power.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Peaks

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints Periods

variable {H : ℕ} {A : Finset ℕ}

def budget (k : ℕ) := ((k+1)*(k+4)+5)/6

theorem budget_enough (k : ℕ) : Intervals.Enough (k+1) (budget k) :=
  Or.inl (by rw [show k+1+3=k+4 by omega,budget]; omega)

private theorem cube (k : ℕ) :
    (((k:ℝ)+1)*(k+4)+5)*(k+2)+6 ≤ 30*(19/10:ℝ)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases k with _|k
    · norm_num
    rcases k with _|k
    · norm_num
    rw [pow_succ]
    push_cast at ih ⊢
    linarith only [ih,show (0:ℝ) ≤ k by positivity,show (0:ℝ) ≤ k^2 by positivity,
      show (0:ℝ) ≤ k^3 by positivity]

theorem budget_bound (pd : 0 < D) :
    (budget D.log2:ℝ)*(1+Real.log D) + 1 ≤ 5*(19/10:ℝ)^D.log2 := by
  have h : (D:ℝ) ≤ 2^(D.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n := D)).le
  have a := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at a
  have b : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have c := mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ) ≤ D.log2+1)
  have r : 6*(budget D.log2:ℝ) ≤ ((D.log2:ℝ)+1)*(D.log2+4)+5 := by
    exact_mod_cast Nat.mul_div_le ((D.log2+1)*(D.log2+4)+5) 6
  have m := mul_le_mul_of_nonneg_right r (by positivity : (0:ℝ) ≤ D.log2+2)
  have l := mul_le_mul_of_nonneg_left (show 1+Real.log D ≤ (D.log2:ℝ)+2 by
    linarith only [a,c]) (by positivity : (0:ℝ) ≤ budget D.log2)
  linarith only [cube D.log2,m,l]

theorem budget_scale (pd : 0 < D) :
    (19/10:ℝ)^D.log2 ≤ (D:ℝ)^(19/20:ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 20 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ D),
    show (19/20:ℝ)*((20:ℕ):ℝ) = ((19:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    ← pow_mul,mul_comm D.log2,pow_mul]
  have f : (19/10:ℝ)^20 ≤ 2^19 := by norm_num
  have m : (2:ℝ)^D.log2 ≤ D := by exact_mod_cast (Nat.le_log2 pd.ne').mp le_rfl
  refine (pow_le_pow_left₀ (by positivity) f _).trans ?_
  rw [← pow_mul,mul_comm 19,pow_mul]
  exact pow_le_pow_left₀ (by positivity) m _

theorem window_power (pos : 0 < D) (inside : ∀ x ∈ A, B ≤ x ∧ x < B+D)
    (px : ∀ x ∈ A, 0 < x) : ∑ x ∈ A, normalized x ≤ 17*(D:ℝ)^(19/20:ℝ) := by
  have a := window_sum pos inside (budget_enough D.log2) px
  linarith only [a,budget_bound pos,budget_scale pos]

end
end Peaks
end ConjectureLab.Collatz

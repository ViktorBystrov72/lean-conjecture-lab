module

public import ConjectureLab.CollatzLinearScanPeriod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Locating a power of two in the sampling window

If every odd state is at least 2^k the window contains
a power of two of index at least k. A simple polynomial
bound on the clock follows from the two-logarithm estimate.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace LinearScan

noncomputable section

open Finset Filter Partners Periods CycleRows OddMass Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}
variable {P m : ℕ}

theorem extent (h : Lap n P) (lo : ∀ x ∈ odds n P, 2^k ≤ x) :
    (2:ℝ)^k ≤ oddSteps P n / (2*gap P (oddSteps P n)) := by
  have a : 3*gap P (oddSteps P n) ≤ (oddSteps P n:ℝ)/2^k := by
    apply (odd_charge h).trans
    calc
      _ ≤ ∑ _x ∈ odds n P, 1/(2:ℝ)^k := sum_le_sum fun x hx =>
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast lo x hx)
      _ = _ := by simp [odds_card h,div_eq_mul_inv]
  rw [le_div_iff₀ (by positivity)] at a
  have g := h.positive
  rw [le_div_iff₀ (by positivity)]
  linarith only [a,mul_pos g (show (0:ℝ)<2^k by positivity)]

theorem choose_window (h : Lap n P) (lo : ∀ x ∈ odds n P, 2^k ≤ x) :
    ∃ j ≥ k, Window P (oddSteps P n) (2^j) := by
  have g := h.positive
  have a := extent h lo
  obtain ⟨j,r,l⟩ := exists_nat_pow_near
    ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans a) (by norm_num : (1:ℝ)<2)
  have e : k < j+1 := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (a.trans_lt l)
  rw [le_div_iff₀ (by positivity)] at r
  rw [div_lt_iff₀ (by positivity),pow_succ] at l
  refine ⟨j,by omega,?_⟩
  unfold Window
  push_cast
  constructor <;> linarith only [r,l]

theorem Window.upper (b : Window P (oddSteps P n) d) (h : Lap n P) :
    (d:ℝ) ≤ 8*(P:ℝ)^16 := by
  have e := LogTwoThree.uniform_bound h.long (oddSteps P n)
  change 1 ≤ 16*(P:ℝ)^15 * |gap P (oddSteps P n)| at e
  rw [abs_of_pos h.positive] at e
  have r : (oddSteps P n:ℝ) ≤ P := by exact_mod_cast oddSteps_le P n
  have a := mul_le_mul_of_nonneg_right e (Nat.cast_nonneg d : (0:ℝ) ≤ d)
  have f := mul_le_mul_of_nonneg_left (b.1.trans r)
    (by positivity : (0:ℝ) ≤ 8*(P:ℝ)^15)
  linarith only [a,f]

end
end LinearScan
end ConjectureLab.Collatz

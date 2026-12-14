module

public import ConjectureLab.CollatzLinearScanLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A single rational inequality at each dyadic scale

Each sufficiently late sampling window forces a value
above one. Escape would force divergence to infinity.
The universal upper bound remains open.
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

def diagnostic (j : ℕ) := 8*(4096*measured 12 j)^16*((2:ℝ)^j)^15

def Small (k : ℕ) := ∀ j ≥ k, diagnostic j < 1

theorem diagnostic_eq (j : ℕ) : diagnostic j = 2^(195+15*j) * measured 12 j^16 := by
  rw [diagnostic,pow_add,Nat.mul_comm 15,pow_mul,mul_pow]
  ring

theorem cycle_test (h : Lap n P) (b : Window P (oddSteps P n) (2^j))
    (l : 4 ≤ j) : 1 < diagnostic j := by
  have z := marked_all h b (clock_large l)
  have g := (b.upper h).trans_lt (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ z (Nat.cast_nonneg _) (by decide : 16 ≠ 0)) (by norm_num : (0:ℝ)<8))
  rw [Nat.cast_pow,Nat.cast_ofNat] at g
  apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2^j by positivity)
  rw [mul_one,diagnostic]
  exact g.trans_eq (by ring)

theorem diagnostic_grows (a : ¬NoEscape) : Tendsto diagnostic atTop atTop := by
  have g := mass_nonnegative.lt_of_ne (Ne.symm (mt mass_zero_iff.mp a))
  have m := (measured_limit 12).eventually (lt_mem_nhds (half_lt_self g))
  have p : 0 < 8*(4096*(massLimit/2))^16 := by positivity
  have l := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2^15)).const_mul_atTop p
  apply tendsto_atTop_mono' _ ?_ l
  filter_upwards [m] with j b
  rw [diagnostic,← pow_mul,Nat.mul_comm 15,pow_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left b.le (by norm_num)) _)
      (by norm_num)) (by positivity)

theorem Small.no_escape (a : Small k) : NoEscape := by
  by_contra bad
  obtain ⟨j,r,l⟩ := ((diagnostic_grows bad).eventually (eventually_ge_atTop 1) |>.and
    (eventually_ge_atTop k)).exists
  exact (a j l).not_ge r

end
end LinearScan
end ConjectureLab.Collatz

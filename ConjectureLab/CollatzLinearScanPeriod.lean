module

public import ConjectureLab.CollatzLinearScanVisible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A linear number of starting values suffices to test a period

Use a threshold 1/N with N at least 8d times one plus
the gap. Then N times the forward sum exceeds the period.
The multiplier 4096 works for all positive cycles.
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

theorem marked (h : Lap n P) (b : Window P (oddSteps P n) d)
    (l : k ≤ d) (m : 8*(1+gap P (oddSteps P n))*d ≤ 2^k) :
    (P:ℝ) < 2^k * Occupancy.amount d k := by
  have a := mul_le_mul_of_nonneg_left (retention h b) (by positivity : (0:ℝ) ≤ 4*d)
  have c := mul_le_mul_of_nonneg_right m (load_nonneg n P d)
  have e := mul_le_mul_of_nonneg_left (load_bound h (b.pos h) l)
    (by positivity : (0:ℝ) ≤ 2^k)
  rw [mul_add,mul_div_cancel₀ _ (by positivity)] at e
  linarith only [a,b.2,c,e,b.period h]

def measured (r j : ℕ) := Occupancy.amount (2^j) (r+j)

theorem marked_dyadic {r : ℕ} (h : Lap n P) (b : Window P (oddSteps P n) (2^j))
    (l : r+j ≤ 2^j) (m : 8*(1+gap P (oddSteps P n)) ≤ 2^r) :
    (P:ℝ) < 2^r * 2^j * measured r j := by
  rw [← pow_add]
  exact marked h b l (by
    rw [pow_add,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right m (by positivity))

theorem marked_all (h : Lap n P) (b : Window P (oddSteps P n) (2^j))
    (l : 12+j ≤ 2^j) : (P:ℝ) < 4096 * 2^j * measured 12 j := by
  simpa only [show (2:ℝ)^12 = 4096 by norm_num] using
    marked_dyadic h b l (by linarith only [gap_cap h])

theorem marked_high (h : Lap n P) (b : Window P (oddSteps P n) (2^j))
    (l : 4+j ≤ 2^j) (hi : ∀ x ∈ vertices n P, 2^200 ≤ x) :
    (P:ℝ) < 16 * 2^j * measured 4 j := by
  simpa only [show (2:ℝ)^4 = 16 by norm_num] using
    marked_dyadic h b l (by linarith only [small_gap h hi])

end
end LinearScan
end ConjectureLab.Collatz

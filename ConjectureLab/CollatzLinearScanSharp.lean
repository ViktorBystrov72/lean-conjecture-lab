module

public import ConjectureLab.CollatzLinearScanScales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The exponent one half at a source cutoff of sixteen times the depth

Sharp logarithmic separation is an explicit assumption.
Only cycles above a fixed floor need the improved separation.
The finite index found here has no specified numerical value.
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

theorem Window.large (b : Window P (oddSteps P n) d) (h : Lap n P)
    (l : 8*m^16 ≤ d) : m ≤ P := by
  have a : d ≤ 8*P^16 := by exact_mod_cast b.upper h
  exact (Nat.pow_le_pow_iff_left (by decide : 16 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_left (l.trans a) (by decide : 0 < 8))

theorem Window.power (b : Window P (oddSteps P n) d) (h : Lap n P) (e : 0 < δ)
    (l : 1 ≤ (P:ℝ)^(1+δ) * |gap P (oddSteps P n)|) :
    (d:ℝ)^((2+δ)⁻¹) ≤ P := by
  have pp : (0:ℝ) < P := by exact_mod_cast h.long
  rw [abs_of_pos h.positive] at l
  apply (rpow_inv_le_iff_of_pos (by positivity) pp.le (by linarith)).mpr
  rw [show (2:ℝ)+δ=1+δ+1 by ring,rpow_add pp,rpow_one]
  have r : (oddSteps P n:ℝ) ≤ P := by exact_mod_cast oddSteps_le P n
  have a := mul_le_mul_of_nonneg_right l (Nat.cast_nonneg d : (0:ℝ) ≤ d)
  have g := mul_le_mul_of_nonneg_left (b.1.trans r)
    (by positivity : (0:ℝ) ≤ (P:ℝ)^(1+δ))
  linarith only [a,g,Nat.cast_nonneg (α := ℝ) d]

theorem high_obstruction (h : Lap n P) (b : Window P (oddSteps P n) (2^j)) (e : 0 < δ)
    (l : 1 ≤ (P:ℝ)^(1+δ) * |gap P (oddSteps P n)|) (v : 1-(2+δ)⁻¹ ≤ q)
    (c : 4+j ≤ 2^j) (hi : ∀ x ∈ vertices n P, 2^200 ≤ x) :
    1 < 16 * scaled 4 q j := by
  have r := b.power h e l
  rw [Nat.cast_pow,Nat.cast_ofNat] at r
  have a := (rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    (by linarith only [v] : 1-q ≤ (2+δ)⁻¹)).trans r
  have g := a.trans_lt (marked_high h b c hi)
  rw [rpow_sub (by positivity),rpow_one,div_lt_iff₀ (by positivity)] at g
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^j)
  rw [mul_one,scaled]
  exact g.trans_eq (by ring)

end
end LinearScan
end ConjectureLab.Collatz

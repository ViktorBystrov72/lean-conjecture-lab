module

public import ConjectureLab.CollatzOccupancyDiscard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Recovering the power bounds from a forward computation

For d = 2^j the source limit is d^b. The difference
from the entire row remains summable after multiplication
by the full saving power and the logarithmic weight.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Occupancy

noncomputable section

open Finset Filter Descent Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}

def readout (b j : ℕ) := amount (2^j) (b*j)
def differenceAt (b j : ℕ) := OddMass.row (2^j) - readout b j

theorem scaled_errors (p : 0 < b) :
    Summable (fun j => scale (b*j) * differenceAt b j) := by
  have a := truncation_sum.comp_injective (i := fun j => b*j)
    (fun _ _ h => Nat.eq_of_mul_eq_mul_left p h)
  refine a.of_norm_bounded_eventually_nat ?_
  filter_upwards [clock_ready b] with j l
  have g : 0 ≤ differenceAt b j := sub_nonneg.mpr (scan_lower l)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (scale_pos _).le g)]
  exact scan_error l

theorem weighted_errors (p : 0 < b) (h : q ≤ savingOrder b) :
    Summable (fun j => ((↑((2:ℕ)^j):ℝ)^q) * differenceAt b j) := by
  refine (scaled_errors p).of_norm_bounded_eventually_nat ?_
  filter_upwards [clock_ready b] with j l
  have g : 0 ≤ differenceAt b j := sub_nonneg.mpr (scan_lower l)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) g),scale_poly]
  refine mul_le_mul_of_nonneg_right ?_ g
  have a : 1 ≤ (↑((2:ℕ)^j):ℝ) := by exact_mod_cast (Nat.two_pow_pos j : 1 ≤ 2^j)
  exact (rpow_le_rpow_of_exponent_le a h).trans (le_mul_of_one_le_left (by positivity)
    (one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by norm_num)))

theorem readout_limit (p : 0 < b) :
    Tendsto (readout b) atTop (nhds OddMass.massLimit) := by
  have h : 0 ≤ savingOrder b := mul_nonneg (Nat.cast_nonneg _)
    (by linarith only [exponent_lt])
  have g := (weighted_errors p h).tendsto_atTop_zero
  have e := (OddMass.row_limit.comp CycleRows.dyadic_depth).sub g
  simpa only [Function.comp_def,differenceAt,rpow_zero,one_mul,sub_sub_cancel,sub_zero] using e

theorem readout_zero (p : 0 < b) :
    Tendsto (readout b) atTop (nhds 0) ↔ NoEscape := by
  rw [← OddMass.mass_zero_iff]
  exact ⟨fun e => tendsto_nhds_unique (readout_limit p) e,
    fun e => e ▸ readout_limit p⟩

end
end Occupancy
end ConjectureLab.Collatz

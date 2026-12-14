module

public import ConjectureLab.CollatzLinearScanChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A fixed multiple of the depth preserves the escape mass

Every multiplier 2^m with fixed nonnegative m gives the
same limiting mass. Only the larger multipliers will be
used to detect periods.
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

open Occupancy

theorem amount_mono (d : ℕ) (l : j ≤ k) : amount d j ≤ amount d k := by
  have a : scan d (2^j) ⊆ scan d (2^k) := by
    intro x hx
    obtain ⟨e,b⟩ := scan_iff.mp hx
    exact scan_iff.mpr ⟨e,b.trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l))⟩
  unfold amount
  exact sum_le_sum_of_subset_of_nonneg a (fun x _ _ => OddMass.weight_nonneg _ _)

theorem clock_large (h : 4 ≤ j) : 12+j ≤ 2^j := by
  induction j,h using Nat.le_induction with
  | base => decide
  | succ j _ ih => rw [pow_succ]; omega

theorem time_large (m : ℕ) : ∀ᶠ j in atTop, m+j ≤ 2^j := by
  filter_upwards [eventually_ge_atTop (m+1)] with j l
  exact (by omega : m+j ≤ 2*j).trans (CycleRows.power_bound (by omega))

theorem measured_limit (m : ℕ) :
    Tendsto (measured m) atTop (nhds massLimit) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (readout_limit (by decide : 0 < 1))
    (row_limit.comp dyadic_depth)
  · exact Eventually.of_forall fun j => amount_mono _ (by omega : 1*j ≤ m+j)
  exact (time_large m).mono fun j h => (amount_le h).trans (partialRow_le _ _)

theorem measured_zero (m : ℕ) :
    Tendsto (measured m) atTop (nhds 0) ↔ NoEscape := by
  rw [← mass_zero_iff]
  exact ⟨fun h => tendsto_nhds_unique (measured_limit _) h, fun h => h ▸ measured_limit m⟩

theorem measured_nonneg (m j : ℕ) : 0 ≤ measured m j := amount_nonneg _ _

end
end LinearScan
end ConjectureLab.Collatz

module

public import ConjectureLab.CollatzOccupancyTotal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A common upper bound over all locations and starting states

The bound depends only on the width. It also applies to
the full set of periodic points at once.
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

open Periods

def Packed (U : Set ℕ) : Prop :=
  ∀ {B k : ℕ} {S : Finset ℕ}, ↑S ⊆ U → Inside B k S → normal k * S.card ≤ majorant k

theorem track_packed {U : Set ℕ} (h : Track U) : Packed U := by
  intro B k S u e
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (track_count h u e))
    (normal_pos k).le).trans (le_add_of_nonneg_right (overhead_nonneg k))

theorem states_packed (n : ℕ) : Packed (states n) := by
  intro B k S u e
  have r := orbit_count u e (H := k*(k+3)) (by unfold long; omega)
  have a := mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr r) (normal_pos k).le
  push_cast at a
  rw [majorant,density,overhead,← mul_add]
  exact a

theorem weight_mono (h : j ≤ k) : weight j ≤ weight k :=
  rpow_le_rpow (by positivity) (add_le_add_left (Nat.cast_le.mpr h) _) (by norm_num)

theorem binary_count (p : 0 < δ) :
    ∀ᶠ k in atTop, ∀ {U : Set ℕ} {B : ℕ} {S : Finset ℕ}, Packed U →
      ↑S ⊆ U → Inside B k S → weight k * S.card < δ * rate^k := by
  filter_upwards [majorant_summable.tendsto_atTop_zero.eventually (gt_mem_nhds p)]
    with k h U B S t u e
  have b := (t u e).trans_lt h
  rw [normal,div_mul_eq_mul_div,div_lt_iff₀ (pow_pos rate_pos _)] at b
  exact b

theorem fit (p : 0 < d) : rate^(Nat.log 2 d) ≤ (d:ℝ)^exponent := by
  have a : (2:ℝ)^(Nat.log 2 d) ≤ d := by exact_mod_cast Nat.pow_log_le_self 2 p.ne'
  have b := rpow_le_rpow (by positivity) a exponent_pos.le
  rwa [← rpow_natCast_mul (by norm_num),mul_comm, rpow_mul_natCast (by norm_num),base_eq] at b

end
end Occupancy
end ConjectureLab.Collatz

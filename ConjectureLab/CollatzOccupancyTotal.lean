module

public import ConjectureLab.CollatzOccupancyOrbits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A uniform convergent majorant for complete orbits

Each binary block has its own common bound independent
of the starting integer. Summing gives a bound on the
critical moment over distinct visited states.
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

theorem overhead_summable : Summable overhead := by
  have p := rate_pos
  have g : ‖rate⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p)]
    exact inv_lt_one_of_one_lt₀ rate_gt
  have t (i : ℕ) := summable_pow_mul_geometric_of_norm_lt_one i g
  refine Summable.of_nonneg_of_le overhead_nonneg ?_
    (((t 3).add ((t 2).mul_left 4)).add ((t 1).mul_left 3))
  intro k
  have e : weight k ≤ (k:ℝ)+1 := rpow_le_self_of_one_le
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by norm_num)
  have b := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right e
    (by positivity : (0:ℝ) ≤ rate^k)) (by positivity : 0 ≤ (k:ℝ)*(k+3))
  refine b.trans_eq ?_
  simp only [inv_pow,pow_one]
  field_simp
  ring

def majorant (k : ℕ) := density k + overhead k

theorem majorant_nonneg (k : ℕ) : 0 ≤ majorant k :=
  add_nonneg (density_nonneg _) (overhead_nonneg _)

theorem majorant_summable : Summable majorant := density_summable.add overhead_summable

theorem orbit_sum (n : ℕ) :
    Summable (bill (states n)) ∧ ∑' x, bill (states n) x ≤ ∑' k, majorant k :=
  bill_sum (orbit_block n) majorant_summable

theorem uniform_orbits (f : ℕ → ℕ) :
    Summable (fun k => block (bill (states (f k))) k) :=
  Summable.of_nonneg_of_le (fun k => block_nonneg (bill_nonneg _) k)
    (fun k => orbit_block (f k) k) majorant_summable

end
end Occupancy
end ConjectureLab.Collatz

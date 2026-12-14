module

public import ConjectureLab.CollatzOccupancyPolynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Power bounds preserved by polynomial truncation

For a prescribed saving order the passage in both
directions uses the same exponent. Any positive integral
power for the source window preserves the limiting mass.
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

def sampleValue (b : ℕ) (q : ℝ) (j : ℕ) := ((↑((2:ℕ)^j):ℝ)^q) * observed b j
def SampleBound (b : ℕ) (q : ℝ) := ∃ M : ℝ, ∀ᶠ j in atTop, sampleValue b q j ≤ M

theorem sample_le (b : ℕ) (q : ℝ) (j : ℕ) :
    sampleValue b q j ≤ CurveBounds.scaledRow q (2^j) :=
  mul_le_mul_of_nonneg_left (partialRow_le _ _) (by positivity)

theorem sample_difference (h : q ≤ savingOrder b) (j : ℕ) :
    CurveBounds.scaledRow q (2^j) - sampleValue b q j ≤ scale (b*j) * omitted b j := by
  rw [CurveBounds.scaledRow,sampleValue,← mul_sub,scale_poly]
  refine mul_le_mul_of_nonneg_right ?_ (omitted_nonneg _ _)
  have p : 1 ≤ (↑((2:ℕ)^j):ℝ) := by exact_mod_cast (Nat.two_pow_pos j : 1 ≤ 2^j)
  exact (rpow_le_rpow_of_exponent_le p h).trans (le_mul_of_one_le_left (by positivity)
    (one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by norm_num)))

theorem sample_equiv (p : 0 < b) (h : q ≤ savingOrder b) :
    SampleBound b q ↔ CurveBounds.PowerBound q := by
  constructor
  · rintro ⟨M,e⟩
    refine ⟨M+1,?_⟩
    filter_upwards [e,(errors_summable p).tendsto_atTop_zero.eventually
      (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with j a l
    linarith only [a,l,sample_difference h j]
  rintro ⟨M,e⟩
  exact ⟨M,e.mono fun j a => (sample_le _ _ j).trans a⟩

theorem sample_limit (p : 0 < b) :
    Tendsto (observed b) atTop (nhds OddMass.massLimit) := by
  have g := (errors_summable p).tendsto_atTop_zero
  have a : Tendsto (omitted b) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds (x := (0:ℝ))) g (omitted_nonneg b) fun j => ?_
    refine le_mul_of_one_le_left (omitted_nonneg _ _) ?_
    rw [scale,one_le_div (pow_pos damp_pos _)]
    exact (pow_le_one₀ damp_pos.le damp_lt.le).trans
      (one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by norm_num))
  have e := (OddMass.row_limit.comp CycleRows.dyadic_depth).sub a
  simpa only [Function.comp_def,omitted,sub_sub_cancel,sub_zero] using e

theorem sample_zero (p : 0 < b) :
    Tendsto (observed b) atTop (nhds 0) ↔ NoEscape := by
  rw [← OddMass.mass_zero_iff]
  exact ⟨fun e => tendsto_nhds_unique (sample_limit p) e,
    fun e => e ▸ sample_limit p⟩

end
end Occupancy
end ConjectureLab.Collatz

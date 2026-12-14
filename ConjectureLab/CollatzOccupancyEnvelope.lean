module

public import ConjectureLab.CollatzOccupancyLengths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A summable envelope for reciprocal costs above a moving floor

Each new binary block enters with a factor rho/2. The
geometrically weighted future of a summable sequence is
still summable over all choices of the initial block.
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

def damp : ℝ := rate/2
def envelope (k : ℕ) := ∑' j, damp^j * majorant (j+k)

theorem damp_pos : 0 < damp := div_pos rate_pos (by norm_num)
theorem damp_lt : damp < 1 := (div_lt_one (by norm_num)).mpr rate_lt

theorem envelope_nonneg (k : ℕ) : 0 ≤ envelope k :=
  tsum_nonneg fun j => mul_nonneg (pow_nonneg damp_pos.le j) (majorant_nonneg _)

theorem envelope_row (k : ℕ) : Summable (fun j => damp^j * majorant (j+k)) := by
  refine Summable.of_nonneg_of_le
    (fun j => mul_nonneg (pow_nonneg damp_pos.le j) (majorant_nonneg _)) ?_
    ((summable_nat_add_iff k).mpr majorant_summable)
  intro j
  exact mul_le_of_le_one_left (majorant_nonneg _) (pow_le_one₀ damp_pos.le damp_lt.le)

theorem envelope_step (k : ℕ) : envelope k = majorant k + damp * envelope (k+1) := by
  rw [envelope,(envelope_row k).tsum_eq_zero_add,pow_zero,one_mul,zero_add,
    envelope,← tsum_mul_left]
  congr 1
  exact tsum_congr fun j => by rw [pow_succ',mul_assoc,add_right_comm j 1 k,add_assoc]

theorem envelope_summable : Summable envelope := by
  let C := ∑' i, majorant i
  refine summable_of_sum_range_le envelope_nonneg (c := C/(1-damp)) fun N => ?_
  have e : (1-damp) * ∑ k ∈ range N, envelope k =
      ∑ k ∈ range N, majorant k + damp * (envelope N - envelope 0) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ,sum_range_succ]
      linarith only [ih,envelope_step N]
  rw [le_div_iff₀ (sub_pos.mpr damp_lt),mul_comm,e]
  have g : ∑ i ∈ range N, majorant i + envelope N ≤ C := by
    rw [show C = ∑ i ∈ range N, majorant i + ∑' j, majorant (j+N) from
      (majorant_summable.sum_add_tsum_nat_add N).symm]
    exact add_le_add le_rfl ((envelope_row N).tsum_le_tsum (fun j =>
      mul_le_of_le_one_left (majorant_nonneg (j+N)) (pow_le_one₀ damp_pos.le damp_lt.le))
      ((summable_nat_add_iff N).mpr majorant_summable))
  linarith only [g,mul_nonneg damp_pos.le (envelope_nonneg 0),
    mul_le_of_le_one_left (envelope_nonneg N) damp_lt.le]

end
end Occupancy
end ConjectureLab.Collatz

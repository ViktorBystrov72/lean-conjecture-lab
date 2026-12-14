module

public import ConjectureLab.CollatzDescentSquareRoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A certified tail at the critical Dirichlet exponent

The same reserve pays for each successive block. Its explicit
rate bounds the mass of all unseen starts that stay at or
above their initial value for their binary time window.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

def allowance (k : ℕ) : ℝ := remaining k / charge 2 critical

theorem charge_two : 0 < charge 2 critical := charge_pos critical_pos.le critical_two rate_lt

theorem allowance_nonneg (k : ℕ) : 0 ≤ allowance k :=
  div_nonneg (remaining_nonneg k) charge_two.le

theorem allowance_limit : Tendsto allowance atTop (nhds 0) := by
  have a := remaining_limit.div_const (charge 2 critical)
  rw [zero_div] at a
  exact a

theorem allowance_sqrt (k : ℕ) :
    allowance k ≤ 8/Real.sqrt ((k:ℝ)+1) / charge 2 critical :=
  div_le_div_of_nonneg_right (remaining_sqrt _) charge_two.le

theorem block_paid (k : ℕ) : block criticalWeight k + allowance (k+1) ≤ allowance k := by
  have a : block criticalWeight k ≤ share rate k := by
    simpa only [test_count,base_eq,share,criticalWeight] using
      weight_upper exponent_pos.le (test_nonneg 1) k
  rw [allowance,allowance]
  have p := charge_two
  field_simp
  linarith only [remaining_step k,mul_le_mul_of_nonneg_left a p.le]

theorem bit_limit : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.lt_two_pow_self.le) tendsto_id

theorem paid_prefix (f : ℕ → ℝ) (k : ℕ) :
    ∑ x ∈ range (2^(k+1)), f x = ∑ x ∈ range (2^k), f x + block f k := by
  rw [pow_succ,mul_two,sum_range_add]
  rfl

theorem residual_le (k : ℕ) : residual (2^k) ≤ allowance k := by
  let g (j : ℕ) := ∑ x ∈ range (2^j), criticalWeight x + allowance j
  have a : Antitone g := by
    apply antitone_nat_of_succ_le
    intro j
    unfold g
    rw [paid_prefix,add_assoc]
    exact add_le_add le_rfl (block_paid j)
  have t : Tendsto g atTop (nhds (∑' x, criticalWeight x)) := by
    have b := (weight_ok.hasSum.tendsto_sum_nat.comp bit_limit).add allowance_limit
    rw [add_zero] at b
    exact b
  rw [residual,sub_le_iff_le_add,add_comm]
  exact a.le_of_tendsto t k

theorem residual_sqrt (k : ℕ) :
    residual (2^k) ≤ 8/Real.sqrt ((k:ℝ)+1) / charge 2 critical :=
  (residual_le k).trans (allowance_sqrt k)

end
end Descent
end ConjectureLab.Collatz

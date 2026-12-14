module

public import ConjectureLab.CollatzDescentTailLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The actual critical tail has square-root order

The reverse bound uses the mass of actual positive integers
satisfying the binary time test. Thus even an exact accounting
of all those integers cannot give a geometrically small tail.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

open Real

theorem residual_step (k : ℕ) :
    residual (2^k) = block criticalWeight k + residual (2^(k+1)) := by
  rw [residual,residual,paid_prefix]
  ring

theorem mixed_residual (k : ℕ) : mixed critical k ≤ 5 * residual (2^k) := by
  let f (i : ℕ) := 5 * residual (2^i) - mixed critical i
  have a : Antitone f := by
    apply antitone_nat_of_succ_le
    intro i
    unfold f
    linarith only [residual_step i,mixed_block i]
  have b : Tendsto f atTop (nhds 0) := by
    have h := ((residual_limit.comp bit_limit).const_mul 5).sub mixed_limit
    rw [mul_zero,sub_zero] at h
    exact h
  exact sub_nonneg.mp (a.le_of_tendsto b k)

theorem residual_sqrt_lower (k : ℕ) :
    1/(500*√((k:ℝ)+1)) ≤ residual (2^k) := by
  have e : 1/(500*√((k:ℝ)+1)) = 1/(100*√((k:ℝ)+1))/5 := by ring
  rw [e,div_le_iff₀ (by norm_num),mul_comm (residual _)]
  exact (mixed_sqrt_lower k).trans (mixed_residual k)

theorem allowance_sqrt_lower (k : ℕ) :
    1/(500*√((k:ℝ)+1)) ≤ allowance k :=
  (residual_sqrt_lower k).trans (residual_le k)

theorem tail_order (k : ℕ) :
    1/(500*√((k:ℝ)+1)) ≤ residual (2^k) ∧
    residual (2^k) ≤ allowance k ∧ allowance k ≤ 8/√((k:ℝ)+1)/charge 2 critical :=
  ⟨residual_sqrt_lower k,residual_le k,allowance_sqrt k⟩

end
end Descent
end ConjectureLab.Collatz

module

public import ConjectureLab.CollatzOccupancyRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A uniform tail estimate for odd inverse sums

Retain source starts below 2^k. Up to 32^k use the
label bound at the given depth. Beyond 32^k the elementary
uniform tail has a strictly faster exponential decay.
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

def allowance (k : ℕ) := envelope k + scale k * OddMass.error k

theorem allowance_nonneg (k : ℕ) : 0 ≤ allowance k :=
  add_nonneg (envelope_nonneg k) (mul_nonneg (scale_pos k).le (OddMass.error_pos k).le)

theorem allowance_sum : Summable allowance := envelope_summable.add margin_decay

theorem row_bound (l : long (5*k) d) :
    scale k * (OddMass.row d - partialRow d k) ≤ allowance k := by
  have b : OddMass.row d ≤ partialRow d (5*k) + OddMass.error k := by
    simpa only [partialRow,OddMass.prefixMass,pow_mul,show (2:ℕ)^5=32 by decide]
      using OddMass.row_le d k
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right b (partialRow d k)) (scale_pos k).le
  rw [allowance]
  linarith only [h,partialRow_range l (by omega : k ≤ 5*k)]

theorem uniform_rows {d : ℕ → ℕ} (l : ∀ k, long (5*k) (d k)) :
    Summable (fun k => scale k * (OddMass.row (d k) - partialRow (d k) k)) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (scale_pos k).le (sub_nonneg.mpr
    (partialRow_le _ _))) (fun k => row_bound (l k)) allowance_sum

theorem future_bound (l : long (5*k) d) (h : d ≤ n) :
    scale k * (OddMass.row n - partialRow d k) ≤ allowance k := by
  have a : k ≤ d := by unfold long at l; nlinarith
  have e : partialRow n k ≤ partialRow d k :=
    sum_le_sum fun x hx => OddMass.term_later h
      ((mem_range.mp hx).trans_le (Nat.pow_le_pow_right (by decide) a))
  have g : long (5*k) n := l.trans (Nat.mul_le_mul_left _ h)
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left e _) (scale_pos k).le).trans (row_bound g)

theorem limit_bound (l : long (5*k) d) :
    scale k * (OddMass.massLimit - partialRow d k) ≤ allowance k :=
  le_of_tendsto ((OddMass.row_limit.sub_const _).const_mul _)
    ((eventually_ge_atTop d).mono fun _ h => future_bound l h)

end
end Occupancy
end ConjectureLab.Collatz

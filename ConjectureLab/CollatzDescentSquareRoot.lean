module

public import ConjectureLab.CollatzDescentTransfers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Two-sided square-root bounds for the mixed moment

For the upper estimate sum over all earlier times. For the
lower one the mean depth must still increase by a multiple of
√(k+1) during the next 100(k+1) steps. Monotonicity of the
mixed moment works in opposite directions on these intervals.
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

theorem mixed_sqrt (k : ℕ) : mixed critical k ≤ 8/√((k:ℝ)+1) := by
  have h := sum_le_sum (s := range (k+1)) (fun i hi =>
    mixed_anti (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [sum_const,card_range,nsmul_eq_mul] at h
  have a := depth_upper (k+1)
  have r := sq_sqrt (Nat.cast_nonneg (α := ℝ) (k+1))
  rw [← Nat.cast_add_one,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < √↑(k+1))
  linarith only [h,a,mixed_cumulative (k+1),sqrt_nonneg (↑(k+1):ℝ),
    congrArg (fun z : ℝ => z*mixed critical k) r]

theorem mixed_sqrt_lower (k : ℕ) : 1/(100*√((k:ℝ)+1)) ≤ mixed critical k := by
  have h := depth_interval k (100*(k+1))
  have e : 10*√((k:ℝ)+1) ≤ √((↑(k+100*(k+1):ℕ)):ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (sqrt_nonneg _)
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  have l := depth_lower (k+100*(k+1))
  have g : √(k:ℝ) ≤ √((k:ℝ)+1) := sqrt_le_sqrt (by linarith)
  have p : 0 < √((k:ℝ)+1) := by positivity
  push_cast at h
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ p
  linarith only [e,l,h,g,depth_upper k,p,
    congrArg (fun z : ℝ => z*mixed critical k) (sq_sqrt (show 0 ≤ (k:ℝ)+1 by positivity))]

theorem remaining_sqrt (k : ℕ) : remaining k ≤ 8/√((k:ℝ)+1) :=
  (remaining_le k).trans (mixed_sqrt k)

theorem remaining_limit : Tendsto remaining atTop (nhds 0) := by
  have a : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_sqrt_atTop.comp a).const_div_atTop (8:ℝ)) remaining_nonneg remaining_sqrt

end
end Descent
end ConjectureLab.Collatz

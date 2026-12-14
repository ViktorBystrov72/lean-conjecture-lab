module

public import ConjectureLab.CollatzOccupancyClipping
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Comparison with the second-order mixed moment

A strict gap between growth factors offsets the cost of
clipping. This gives square-root decay for all orders
strictly above critical and at most two.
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

def profileConstant (q : ℝ) := 18 / (factor q - rate)

theorem profileConstant_pos (p : critical < q) : 0 < profileConstant q :=
  div_pos (by norm_num) (sub_pos.mpr (factor_strict p.ne'))

theorem moment_bound (p : critical < q) (h : q ≤ 2) (k : ℕ) :
    moment q critical k ≤ profileConstant q / √((k:ℝ)+1) := by
  have a := factor_strict p.ne'
  have b := rate_pos
  have d : (factor q - rate) * moment q critical k ≤ (3/2:ℝ)^2 * mixed critical k := by
    rw [moment,mixed,← mul_div_assoc,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [prepend_bound h k,decrease p.le k]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr a)
  refine d.trans ((mul_le_mul_of_nonneg_left (mixed_sqrt k) (by norm_num)).trans_eq ?_)
  unfold profileConstant
  field_simp [sub_pos.mpr a]
  ring

theorem mix_mono (h : s ≤ critical) (a : 0 < m) (l : m ≤ w) :
    mix q s w m ≤ mix q critical w m := by
  have b := a.trans_le l
  have f := mul_le_mul_of_nonneg_left (rpow_le_rpow a.le l (sub_nonneg.mpr h))
    (by positivity : (0:ℝ) ≤ w^s*m^(q-critical))
  rw [mul_assoc,← rpow_add a,sub_add_sub_cancel,mul_right_comm,
      ← rpow_add b,add_sub_cancel] at f
  exact f

theorem cost_le_moment (q : ℝ) (k : ℕ) : cost q rate k ≤ moment q critical k :=
  div_le_div_of_nonneg_right
    (total_mono (fun _ _ a l => mix_ge critical_pos.le a l) k) (pow_nonneg rate_pos.le _)

theorem moment_mono (h : s ≤ critical) (q : ℝ) (k : ℕ) :
    moment q s k ≤ moment q critical k :=
  div_le_div_of_nonneg_right (total_mono (fun _ _ a l => mix_mono h a l) k)
    (pow_nonneg rate_pos.le _)

end
end Occupancy
end ConjectureLab.Collatz

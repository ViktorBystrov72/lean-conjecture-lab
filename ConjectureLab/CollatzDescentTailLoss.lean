module

public import ConjectureLab.CollatzDescentTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The mixed moment can lose mass only at a new minimum

Only the halving branch can set a new minimum. Its entire
contribution before updating the minimum is at most the square
of the old minimum whenever that update is necessary.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

theorem free_loss (p : 0 < m) (b : m ≤ w) :
    rate * mix 2 critical w m ≤ children (mix 2 critical) w m + m^(2:ℝ) := by
  have a := p.trans_le b
  rw [rate,← mix_free a.le,children,min_eq_left (by linarith only [p,b] : m ≤ w*(3/2))]
  rcases le_total m (w*(1/2)) with h|h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  have g : 0 < w*(1/2) := by positivity
  have e : mix 2 critical (w*(1/2)) m ≤ mix 2 critical m m :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow g.le h critical_pos.le) (by positivity)
  rw [mix_same p] at e
  rw [min_eq_right h,mix_same g]
  linarith only [e,Real.rpow_nonneg g.le 2]

theorem joint_loss (k : ℕ) :
    rate * joint 2 critical k ≤ joint 2 critical (k+1) + mass 2 k := by
  rw [joint,joint,mass,total_step,total,total,total,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun x _ => free_loss (low_pos _ _) (low_le le_rfl)

theorem mixed_loss (k : ℕ) :
    rate * (mixed critical k - mixed critical (k+1)) ≤ 5 * share rate k := by
  have a := rate_pos
  rw [mixed,mixed,share,pow_succ]
  field_simp
  linarith only [joint_loss k,count_compare k]

theorem share_block (k : ℕ) : share rate k ≤ rate * block criticalWeight k := by
  have h := (block_comp exponent (test_nonneg 1) k).2
  rw [test_count,abs_of_pos exponent_pos,base_eq] at h
  exact h

theorem mixed_block (k : ℕ) :
    mixed critical k - mixed critical (k+1) ≤ 5 * block criticalWeight k := by
  apply le_of_mul_le_mul_left _ rate_pos
  linarith only [mixed_loss k,share_block k]

theorem mixed_limit : Tendsto (mixed critical) atTop (nhds 0) := by
  have a : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((Real.tendsto_sqrt_atTop.comp a).const_div_atTop (8:ℝ)) (mixed_nonneg _) mixed_sqrt

end
end Descent
end ConjectureLab.Collatz

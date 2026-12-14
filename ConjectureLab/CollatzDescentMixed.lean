module

public import ConjectureLab.CollatzDescentExitLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Normalized mixed moments

The mixed moment at the critical exponent decreases after
normalization. The usual potential of the minimum is bounded
by this moment, so any rate of decay controls the tail.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

def mixed (s : ℝ) (k : ℕ) := joint 2 s k / rate^k

def remaining (k : ℕ) := reserve 2 critical k / rate^k

theorem mixed_zero (s : ℝ) : mixed s 0 = 1 := by simp [mixed,joint_zero]

theorem mixed_nonneg (s : ℝ) (k : ℕ) : 0 ≤ mixed s k :=
  div_nonneg (joint_nonneg _ _ _) (pow_nonneg rate_pos.le _)

theorem critical_two : critical < 2 := critical_lt.trans (by norm_num)

theorem mix_lower_min (p : 0 < w) (h : 0 < m) :
    mix 2 critical w (min m w) ≤ mix 2 critical w m :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_min h.le p.le) (min_le_left _ _)
    (sub_nonneg.mpr critical_two.le)) (by positivity)

theorem joint_critical (k : ℕ) : joint 2 critical (k+1) ≤ rate * joint 2 critical k := by
  rw [joint,joint,total_step,total,total,mul_sum]
  refine sum_le_sum fun x _ => ?_
  have p := slope_pos k x
  change children (mix 2 critical) _ _ ≤ _
  rw [rate,← mix_free p.le,children]
  exact add_le_add (mix_lower_min (by positivity) (low_pos _ _))
    (mix_lower_min (by positivity) (low_pos _ _))

theorem mixed_anti : Antitone (mixed critical) := by
  apply antitone_nat_of_succ_le
  intro k
  have a := rate_pos
  rw [mixed,mixed,pow_succ]
  field_simp
  linarith only [joint_critical k]

theorem remaining_nonneg (k : ℕ) : 0 ≤ remaining k :=
  div_nonneg (reserve_nonneg critical_pos.le critical_two _) (pow_nonneg rate_pos.le _)

theorem remaining_le (k : ℕ) : remaining k ≤ mixed critical k := by
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg rate_pos.le _)
  unfold reserve joint budget
  exact total_mono (fun _ _ h _ => sub_le_self _ (mul_nonneg
    (fee_pos critical_pos.le critical_two).le (by positivity))) k

theorem remaining_step (k : ℕ) :
    charge 2 critical * share rate k ≤ remaining k - remaining (k+1) :=
  (mul_le_mul_of_nonneg_left (share_le rate_pos _ k)
    (charge_pos critical_pos.le critical_two rate_lt).le).trans (pay critical_pos.le critical_two k)

end
end Descent
end ConjectureLab.Collatz

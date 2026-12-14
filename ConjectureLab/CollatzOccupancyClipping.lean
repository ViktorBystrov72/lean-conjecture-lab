module

public import ConjectureLab.CollatzOccupancyPowers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Loss from clipping a prepended letter

Only the larger letter can bring the minimum above one.
At a crossing the untruncated moment of order at most two
is bounded by the untruncated second moment.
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

theorem scaled_mix (a : 0 < r) (b : 0 < w) (e : 0 < m) (q s : ℝ) :
    mix q s (r*w) (r*m) = r^q * mix q s w m := by
  unfold mix
  rw [mul_rpow a.le b.le,mul_rpow a.le e.le,mul_mul_mul_comm,← rpow_add a,add_sub_cancel]

theorem clip_low (p : 0 < w) (a : 0 < m) (h : m ≤ 1) (q : ℝ) :
    (1/2:ℝ)^q * mix q critical w m = prepend (1/2) (mix q critical) w m := by
  rw [prepend,min_eq_right (by linarith : (1:ℝ)/2*m ≤ 1),scaled_mix (by norm_num) p a]

theorem clip_high (p : 0 < w) (a : 0 < m) (h : q ≤ 2) :
    (3/2:ℝ)^q * mix q critical w m ≤
      prepend (3/2) (mix q critical) w m + (3/2:ℝ)^2 * mix 2 critical w m := by
  rw [prepend,← scaled_mix (by norm_num) p a,← Real.rpow_two (3/2:ℝ),
    ← scaled_mix (by norm_num) p a]
  rcases le_total (3/2*m) 1 with l|l
  · rw [min_eq_right l]
    exact le_add_of_nonneg_right (by unfold mix; positivity)
  refine le_add_of_nonneg_of_le (by unfold mix; positivity) ?_
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le l (by linarith : q-critical ≤ 2-critical))
    (by positivity)

theorem prepend_bound (h : q ≤ 2) (k : ℕ) :
    factor q * joint q critical k ≤ joint q critical (k+1) + (3/2:ℝ)^2 * joint 2 critical k := by
  rw [joint,joint,total_prepend,joint,total,total,total,total,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [factor,add_mul,clip_low (Peaks.slope_pos k x) (low_pos k x) (low_le_one k x),add_assoc]
  exact add_le_add le_rfl (clip_high (Peaks.slope_pos k x) (low_pos k x) h)

end
end Occupancy
end ConjectureLab.Collatz

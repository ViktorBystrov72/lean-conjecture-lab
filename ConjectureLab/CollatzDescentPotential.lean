module

public import ConjectureLab.CollatzDescentToll
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A nonnegative potential for the minimum

The total over the two children loses a fixed positive
multiple of the power of the minimum when the factor is
strictly smaller than two.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

def budget (q s w m : ℝ) := mix q s w m - fee q s*m^q

theorem budget_nonneg (p : 0 ≤ s) (h : s < q) (a : 0 < m) (l : m ≤ w) :
    0 ≤ budget q s w m :=
  sub_nonneg.mpr ((mul_le_of_le_one_left (by positivity) (fee_le p h)).trans (mix_ge p a l))

theorem budget_drop (p : 0 ≤ s) (h : s < q) (a : 0 < m) (l : m*(1/2) ≤ w) :
    budget q s w (min m w) ≤ budget q s w m := by
  rcases le_total w m with b|b
  · rw [min_eq_right b]
    exact loss_at_drop p h a l b
  rw [min_eq_left b]

theorem mix_free (p : 0 ≤ w) (m s q : ℝ) :
    mix q s (w*(1/2)) m + mix q s (w*(3/2)) m = factor s * mix q s w m := by
  rw [mix,mix,mix,← add_mul,free_pair p,mul_assoc]

theorem budget_step (p : 0 ≤ s) (h : s < q) (a : 0 < m) (l : m ≤ w) :
    children (budget q s) w m ≤
      factor s * budget q s w m - (2-factor s)*fee q s*m^q := by
  have b := a.le.trans l
  refine (add_le_add (budget_drop p h a (show m*(1/2) ≤ w*(1/2) by linarith only [l]))
    (budget_drop p h a (show m*(1/2) ≤ w*(3/2) by linarith only [l,a]))).trans_eq ?_
  unfold budget
  linarith only [mix_free b m s q]

def reserve (q s : ℝ) (k : ℕ) := total k (budget q s)

theorem reserve_nonneg (p : 0 ≤ s) (h : s < q) (k : ℕ) : 0 ≤ reserve q s k := by
  unfold reserve total
  exact sum_nonneg fun x _ => budget_nonneg p h (low_pos k x) (low_le le_rfl)

theorem reserve_zero (q s : ℝ) : reserve q s 0 = 1-fee q s := by
  simp [reserve,total_zero,budget,mix]

theorem reserve_step (p : 0 ≤ s) (h : s < q) (k : ℕ) :
    reserve q s (k+1) ≤ factor s * reserve q s k - (2-factor s)*fee q s*mass q k := by
  rw [reserve,total_step]
  let f (w m : ℝ) := factor s * budget q s w m - (2-factor s)*fee q s*m^q
  refine (total_mono (g := f) (fun w m a l => budget_step p h a l) k).trans_eq ?_
  rw [total,reserve,mass,total,total,mul_sum,mul_sum,← sum_sub_distrib]

end
end Descent
end ConjectureLab.Collatz

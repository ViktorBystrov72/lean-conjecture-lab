module

public import ConjectureLab.CollatzDescentNegative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The exact convergence region

The endpoint is included precisely for powers strictly above
the critical one. For the unweighted count of paths with no
slope below one, the endpoint is included.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

def Region (q L : ℝ) : Prop :=
  factor (min q critical) < L ∨ (critical < q ∧ rate = L)

theorem region_left (h : q ≤ critical) : Region q L ↔ factor q < L := by
  simp [Region,min_eq_left h,not_lt.mpr h]

theorem region_right (h : critical < q) : Region q L ↔ rate ≤ L := by
  rw [Region,min_eq_right h.le, and_iff_right h,rate,← le_iff_lt_or_eq]

theorem cost_left (p : 0 < L) (h : q ≤ critical) :
    Summable (cost q L) ↔ factor q < L := by
  constructor
  · intro f
    by_contra! l
    have d := cost_mono p l f
    rcases le_total 0 q with a|a
    · exact cost_diverges a h d
    exact negative_diverges a d
  intro l
  rcases lt_or_ge q 0 with a|a
  · exact negative_above a l
  exact cost_above a le_rfl l

theorem cost_right (p : 0 < L) (h : critical < q) :
    Summable (cost q L) ↔ rate ≤ L := by
  constructor
  · exact fun f => le_of_not_gt fun l => below p l h.le f
  exact fun l => cost_mono rate_pos l (critical_cost h)

theorem cost_iff (p : 0 < L) (q : ℝ) : Summable (cost q L) ↔ Region q L := by
  rcases le_or_gt q critical with h|h
  · exact (cost_left p h).trans (region_left h).symm
  exact (cost_right p h).trans (region_right h).symm

def share (L : ℝ) (k : ℕ) := count k / L^k

theorem share_nonneg (p : 0 < L) (k : ℕ) : 0 ≤ share L k :=
  div_nonneg (count_nonneg _) (by positivity)

theorem share_le (p : 0 < L) (q : ℝ) (k : ℕ) : share L k ≤ cost q L k :=
  div_le_div_of_nonneg_right (count_le _ _) (by positivity)

theorem share_iff (p : 0 < L) : Summable (share L) ↔ rate ≤ L := by
  rw [← cost_right p (critical_lt.trans (by norm_num : (1:ℝ) < 2))]
  constructor
  · intro h
    refine Summable.of_nonneg_of_le (fun k => (cost_pos p _ k).le) ?_ (h.mul_left 5)
    intro k
    rw [share,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (count_compare k) (by positivity)
  exact fun h => Summable.of_nonneg_of_le (share_nonneg p) (share_le p _) h

theorem share_sum : Summable (share rate) := (share_iff rate_pos).mpr le_rfl

end
end Descent
end ConjectureLab.Collatz

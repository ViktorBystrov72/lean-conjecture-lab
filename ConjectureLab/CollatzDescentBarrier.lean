module

public import ConjectureLab.CollatzDescentIntervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The exact Dirichlet threshold for a fixed barrier

All positive starts are tested through the integer part of
their base-two logarithm. The answer is the same for every
fixed positive fraction up to and including the starting value.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

def test (c : ℝ) (x : ℕ) := mark c (ratio x)

theorem test_nonneg (c : ℝ) (x : ℕ) : 0 ≤ test c x := by
  unfold test mark
  split <;> norm_num

theorem test_one (h : 0 < x) : test 1 x = 1 ↔ Stays (Nat.log 2 x) x := by
  rw [test,mark,ratio,← mark_iff h]
  split <;> simp_all

theorem test_block (c : ℝ) (k : ℕ) : block (test c) k = visits c k (2^k) := by
  unfold block visits window
  refine sum_congr rfl fun i l => ?_
  rw [test,ratio,side_log (mem_range.mp l)]

theorem test_count (k : ℕ) : block (test 1) k = count k :=
  (test_block 1 k).trans (count_exact le_rfl)

theorem barrier_one (a : ℝ) : Summable (weight a (test 1)) ↔ exponent ≤ a := by
  rw [weight_iff a (test_nonneg 1)]
  simp only [test_count]
  exact (share_iff (by positivity)).trans base_iff

theorem barrier_at (p : 0 < c) : Summable (weight exponent (test c)) := by
  rw [weight_iff _ (test_nonneg c),base_eq]
  simp only [test_block]
  exact visits_total p (fun k => 2^k) (fun _ => le_rfl)

theorem barrier_iff (p : 0 < c) (h : c ≤ 1) (a : ℝ) :
    Summable (weight a (test c)) ↔ exponent ≤ a := by
  rw [weight_iff _ (test_nonneg c)]
  constructor
  · intro d
    apply (barrier_one a).mp
    rw [weight_iff _ (test_nonneg _)]
    refine Summable.of_nonneg_of_le (fun k => div_nonneg (block_nonneg (test_nonneg _) _)
      (by positivity)) (fun k => div_le_div_of_nonneg_right ?_ (by positivity)) d
    unfold block test mark
    exact sum_le_sum fun i _ => by split <;> split <;> linarith
  intro l
  have g := (weight_iff _ (test_nonneg c)).mp (barrier_at p)
  exact Summable.of_nonneg_of_le (fun k => div_nonneg (block_nonneg (test_nonneg _) _)
    (by positivity)) (fun k => div_le_div_of_nonneg_left (block_nonneg (test_nonneg c) _)
      (by positivity) (pow_le_pow_left₀ (by positivity)
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) l) k)) g

theorem barrier_total :
    ∑' x, weight exponent (test 1) x ≤ (1-fee 2 critical)/charge 2 critical := by
  have a := critical_lt.trans (by norm_num : (1:ℝ)<2)
  have e (k : ℕ) : block (weight exponent (test 1)) k ≤ cost 2 rate k := by
    refine (weight_upper exponent_pos.le (test_nonneg _) k).trans ?_
    rw [test_count,base_eq]
    exact share_le rate_pos 2 k
  have t := dyadic_bound (weight_pos _ (test_nonneg _)) e (critical_cost a)
  rw [weight_zero,zero_add] at t
  exact t.trans (critical_bound a)

end
end Descent
end ConjectureLab.Collatz

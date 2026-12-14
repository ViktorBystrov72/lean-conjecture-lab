module

public import ConjectureLab.CollatzDescentChecks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The contribution from untested blocks

Each additional slope block costs at most half as much as
its predecessor after scaling. Thus twice the cost of the
first untested block bounds any finite sum starting there.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

theorem untested_nonneg (k : ℕ) : 0 ≤ untested k :=
  (by positivity : (0:ℝ) ≤ 1/4^k).trans (untested_lower _)

theorem untested_step (k : ℕ) : 2 * untested (k+1) ≤ untested k := by
  rw [untested,untested,pow_succ]
  field_simp
  linarith only [count_step k]

theorem envelope_block (n : ℕ) : untested n ≤ envelope n :=
  (untested_upper _).trans (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem block_floor (h : k ≤ j) (n t : ℕ) : untested j ≤ score k n t := by
  by_cases b : j < n
  · have e : band k t j = untested j := ite_eq_right (not_lt.mpr h)
    rw [score,← e]
    exact (single_le_sum (fun i _ => band_nonneg k t i) (mem_range.mpr b)).trans
      (le_add_of_nonneg_right (envelope_pos _).le)
  have e : envelope j ≤ envelope n := by
    unfold envelope
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_not_gt b)) (by norm_num)
  exact (envelope_block j).trans (e.trans (le_add_of_nonneg_left
    (sum_nonneg (fun i _ => band_nonneg k t i))))

theorem slope_budget (h : k ≤ n) (t : ℕ) :
    (∑ j ∈ range n, band k t j) + 2*untested n ≤
      (∑ j ∈ range k, tested t j) + 2*untested k := by
  induction h with
  | refl =>
    rw [sum_congr (s₂ := range k) (g := tested t) rfl
      (fun j b => show band k t j = tested t j from ite_eq_left (mem_range.mp b))]
  | @step n h ih =>
    rw [sum_range_succ,show band k t n = untested n from ite_eq_right (not_lt.mpr h)]
    linarith only [untested_step n,ih]

theorem score_upper (h : k ≤ n) (t : ℕ) :
    score k n t ≤ (∑ j ∈ range k, tested t j) + 2*untested k + envelope n := by
  rw [score]
  exact add_le_add ((le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (untested_nonneg n))).trans (slope_budget h t)) le_rfl

theorem envelope_triple (k : ℕ) : envelope (3*k) ≤ 2*untested k := by
  rw [envelope,pow_mul]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by norm_num)
    (by norm_num : ((31:ℝ)/64)^3 ≤ 1/4) k).trans
      (by simpa only [div_pow,one_pow] using untested_lower k)) (by norm_num)

theorem score_triple (k t : ℕ) :
    score k (3*k) t ≤ (∑ j ∈ range k, tested t j) + 4*untested k := by
  linarith only [score_upper (k := k) (n := 3*k) (by omega) t,envelope_triple k]

end
end Descent
end ConjectureLab.Collatz

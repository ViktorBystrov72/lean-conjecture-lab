module

public import ConjectureLab.CollatzLinearScanMinimum
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Choosing the best common ratio for dyadic rounding

For s between log 2 and twice log 2 the chord of the
exponential is the line 2s/log 2. Both endpoints give
the same lower bound on d times the reciprocal weight.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace LinearScan

noncomputable section

open Finset Filter Partners Periods CycleRows OddMass Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}
variable {P m : ℕ}

theorem chord (a : log 2 ≤ s) (b : s ≤ 2*log 2) :
    log 2 * exp s ≤ 2*s := by
  have p : 0 < log 2 := log_pos (by norm_num)
  let u := (2*log 2 - s) / log 2
  let v := (s - log 2) / log 2
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr b) p.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr a) p.le
  have e : u+v=1 := by unfold u v; field_simp; ring
  have z := convexOn_exp.2 (Set.mem_univ (log 2)) (Set.mem_univ (2*log 2)) hu hv e
  have l : u*log 2 + v*(2*log 2) = s := by unfold u v; field_simp; ring
  simp only [smul_eq_mul,l,show exp (2*log 2) = 4 by
    rw [two_mul,exp_add,exp_log (by norm_num)]; norm_num,exp_log (by norm_num : (0:ℝ)<2)] at z
  refine (mul_le_mul_of_nonneg_left z p.le).trans_eq ?_
  unfold u v
  field_simp
  ring

def Near (d x : ℕ) := log 2 ≤ d/(3*(x:ℝ)) ∧ d/(3*(x:ℝ)) ≤ 2*log 2

theorem nearby (p : 0 < x) : ∃ j, Near (2^j) x := by
  have px : (1:ℝ) ≤ x := by exact_mod_cast p
  have e : 1 ≤ 6*log 2*x := by
    have b := mul_le_mul_of_nonneg_left px
      (show 0 ≤ 6*log 2 by have := log_two_gt_d9; linarith)
    linarith only [b,log_two_gt_d9]
  obtain ⟨j,l,r⟩ := exists_nat_pow_near e (by norm_num : (1:ℝ)<2)
  rw [pow_succ] at r
  refine ⟨j,?_⟩
  unfold Near
  push_cast
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith only [l,r]

theorem Near.interval (a : Near d x) (p : 0 < x) :
    2*x < d ∧ d < 5*x := by
  obtain ⟨l,r⟩ := a
  rw [le_div_iff₀ (by positivity)] at l
  rw [div_le_iff₀ (by positivity)] at r
  have e : (2:ℝ)*x < d ∧ (d:ℝ) < 5*x := by
    constructor <;> linarith only [l,r,
      mul_lt_mul_of_pos_right log_two_gt_d9 (by positivity : (0:ℝ) < x),
      mul_lt_mul_of_pos_right log_two_lt_d9 (by positivity : (0:ℝ) < x),
      show (0:ℝ) < x by positivity]
  exact_mod_cast e

end
end LinearScan
end ConjectureLab.Collatz

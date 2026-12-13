module

public import ConjectureLab.CollatzCycleRowCertificate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Dyadic tests with explicit period cutoffs

One small score excludes all cycles whose chosen depth lies
in the corresponding dyadic interval. A whole tail of such
tests bounds every period.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CycleRows
open Finset

noncomputable section

open OddMass InverseMass Partners Periods Filter

variable {x y z n m i j t d k r b u p : ℕ}

def factor : ℝ := 2^404

theorem factor_pos : 0 < factor := by unfold factor; positivity

theorem factor_le : 4*Real.exp 268 ≤ factor := by
  have e : Real.exp 268 = Real.exp 2^134 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [e]
  apply (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.exp_pos _).le exp_bound.le 134) (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [factor,show 404 = 2+3*134 by decide,pow_add,pow_mul]
  norm_num

theorem score_mono {C D : ℝ} (a : 0 ≤ C) (l : C ≤ D) (d : ℕ) :
    score C d ≤ score D d := by
  unfold score
  gcongr
  · exact mul_nonneg a (row_nonneg d)
  · exact row_nonneg _

theorem dyadic_score (h : Periods.Lap n p) :
    1 ≤ score factor (2^sample p (oddSteps p n)) :=
  (in_band h (sampled h)).trans (score_mono (by positivity) factor_le _)

structure Test (k : ℕ) : Prop where
  bound : ∀ j ≥ k, score factor (2^j) < 1

end
end CycleRows
end ConjectureLab.Collatz

module

public import ConjectureLab.CollatzDescentStationary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Supporting lines for the growth factor

The exponential inequality gives both the global minimum
and a comparison with factors at nearby exponents. These
are the only convexity facts needed for the lower bound.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}

open Real

theorem power_line (p : 0 < r) (s q : ℝ) :
    r^q + (s-q)*(r^q * log r) ≤ r^s := by
  have e : r^q * r^(s-q) = r^s := by rw [← rpow_add p,add_sub_cancel]
  refine le_trans ?_ e.le
  rw [rpow_def_of_pos p (s-q)]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (log r * (s-q)))
    (rpow_nonneg p.le q)]

theorem factor_line (s q : ℝ) :
    factor q + (s-q)*drift q ≤ factor s := by
  unfold factor drift
  linarith only [power_line (by norm_num : (0:ℝ)<1/2) s q,
    power_line (by norm_num : (0:ℝ)<3/2) s q]

theorem factor_min (s : ℝ) : factor critical ≤ factor s := by
  simpa only [drift_zero,mul_zero,add_zero] using factor_line s critical

theorem factor_anti (h : s ≤ q) (p : q ≤ critical) : factor q ≤ factor s :=
  (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
    (drift_nonpos p))).trans (factor_line s q)

theorem cost_diverges (p : 0 ≤ q) (l : q ≤ critical) : ¬ Summable (cost q (factor q)) := by
  rcases p.eq_or_lt with rfl|h
  · exact diverges_zero
  exact diverges_pos h (fun _ _ a => factor_anti a.le l)

theorem drift_continuous : Continuous drift :=
  ((continuous_const_rpow (a := 1/2) (by norm_num)).mul continuous_const).add
    ((continuous_const_rpow (a := 3/2) (by norm_num)).mul continuous_const)

theorem factor_bend (h : 0 < r) (l : r < 1) :
    ∃ s : ℝ, 0 < s ∧ s < critical ∧ factor s * r^(critical-s) < factor critical := by
  have a : factor critical * log r < drift critical := by
    rw [drift_zero]
    exact mul_neg_of_pos_of_neg (factor_pos _) (log_neg h l)
  have e := drift_continuous.continuousAt.eventually (lt_mem_nhds a)
  obtain ⟨s,b,p,c⟩ := (show ∀ᶠ s in nhdsWithin critical (Set.Iio critical),
      factor critical * log r < drift s ∧ 0 < s ∧ s < critical from by
    filter_upwards [e.filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds critical_pos),self_mem_nhdsWithin]
      with s b p c using ⟨b,p,c⟩).exists
  refine ⟨s,p,c,?_⟩
  rw [← lt_div_iff₀ (by positivity),div_eq_mul_inv,← rpow_neg h.le,neg_sub]
  have k := power_line h (s-critical) 0
  rw [rpow_zero] at k
  linarith only [factor_line critical s, mul_lt_mul_of_pos_left b (sub_pos.mpr c),
    mul_le_mul_of_nonneg_left k (factor_pos critical).le]

end
end Descent
end ConjectureLab.Collatz

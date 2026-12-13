module

public import ConjectureLab.CollatzMixedError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A common coefficient on all sufficiently long intervals

For the partial sum through odd count n, every interval of at
least 3^n consecutive targets has the same leading term uniformly
in its location and length.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace MixedSlopes
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def scaled (n b m : ℕ) := window b m (sqSum n) / ((m:ℝ)*n)

theorem scaled_error :
    ∃ K : ℝ, 0 < K ∧ ∀ n b m : ℕ, 0 < n → 3^n ≤ m →
      |scaled n b m - second n / n| ≤ K/n := by
  obtain ⟨K,h,g⟩ := uniform_error
  refine ⟨K,h,?_⟩
  intro n b m pn l
  have a : (3:ℝ)^n ≤ m := by exact_mod_cast l
  have pm : (0:ℝ) < m := (by positivity : (0:ℝ) < 3^n).trans_le a
  have r : 0 < (n:ℝ) := by exact_mod_cast pn
  have e : scaled n b m - second n / n =
      (window b m (sqSum n) - m*second n) / ((m:ℝ)*n) := by
    rw [scaled]
    field_simp
  rw [e,abs_div,abs_of_pos (mul_pos pm r),div_le_iff₀ (mul_pos pm r)]
  exact (g n b m).trans ((mul_le_mul_of_nonneg_left a h.le).trans_eq (by field_simp))

theorem uniform_limit {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b m : ℕ, 3^n ≤ m → |scaled n b m - coefficient| < ε := by
  obtain ⟨K,_,g⟩ := scaled_error
  have l := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop K
  have e := (l.add (linear_growth.sub_const coefficient).abs)
  rw [sub_self,abs_zero,add_zero] at e
  apply ((e.eventually (gt_mem_nhds pos)).and (eventually_ge_atTop 1)).mono
  intro n a b m h
  rw [show scaled n b m - coefficient =
    (scaled n b m - second n/n) + (second n/n - coefficient) by ring]
  exact (abs_add_le _ _).trans_lt ((add_le_add (g n b m a.2 h) le_rfl).trans_lt a.1)

theorem all_shifts (B M : ℕ → ℕ) (long : ∀ᶠ n in atTop, 3^n ≤ M n) :
    Tendsto (fun n => scaled n (B n) (M n)) atTop (nhds coefficient) := by
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  apply ((uniform_limit pos).and long).mono
  intro n a
  rw [Real.dist_eq]
  exact a.1 (B n) (M n) a.2

theorem logarithmic_limit {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ m in atTop, ∀ b, |scaled (Nat.log 3 m) b m - coefficient| < ε := by
  obtain ⟨N,h⟩ := eventually_atTop.1 (uniform_limit pos)
  refine eventually_atTop.2 ⟨3^N,fun m l b => ?_⟩
  have p : 0 < m := (Nat.pow_pos (by decide)).trans_le l
  exact h _ (Nat.le_log_of_pow_le (by decide) l) b m (Nat.pow_log_le_self 3 p.ne')

end
end MixedSlopes
end ConjectureLab.Collatz

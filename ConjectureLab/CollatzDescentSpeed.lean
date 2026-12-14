module

public import ConjectureLab.CollatzDescentCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact exponential threshold of the rational test

Even a time selected separately for each cutoff cannot beat
the exponential rate rho/4. At equality, summability of the
critical shares lets the test pass if every orbit reaches one.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

open Real

theorem untested_large (p : 0 < r) (h : r < rate/4) :
    ∀ᶠ k in atTop, r^k < untested k := by
  have e : r*4 < rate := (lt_div_iff₀ (by norm_num)).mp h
  filter_upwards [rootCount_above (by positivity) e,eventually_ne_atTop 0] with k l a
  rw [untested,lt_div_iff₀ (by positivity),← mul_pow]
  by_contra! b
  have f := rpow_le_rpow (count_nonneg k) b (by positivity : 0 ≤ (k:ℝ)⁻¹)
  rw [pow_rpow_inv_natCast (by positivity) a] at f
  exact l.not_ge f

theorem untested_critical :
    ∀ᶠ k in atTop, 4*untested k < (rate/4)^k := by
  have p := rate_pos
  filter_upwards [share_sum.tendsto_atTop_zero.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with k l
  rw [share,div_lt_iff₀ (by positivity)] at l
  rw [untested,div_pow,← mul_div_assoc]
  exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith only [l])

theorem score_critical (c : CollatzConjecture) :
    ∀ᶠ k in atTop, ∀ᶠ t in atTop, score k (3*k) t < (rate/4)^k := by
  filter_upwards [untested_critical] with k l
  have e : ∀ᶠ t in atTop, ∀ j ∈ range k, tested t j = 0 :=
    (eventually_all_finset _).mpr fun j _ => tested_empty c j
  filter_upwards [e] with t h
  have b := score_triple k t
  rw [sum_eq_zero h,zero_add] at b
  exact b.trans_lt l

theorem score_necessary (p : 0 < r) (l : r < 1)
    (a : ∃ᶠ k in atTop, ∃ n t, score k n t < r^k) :
    CollatzConjecture ∧ rate/4 ≤ r := by
  constructor
  · intro x z
    let b := Nat.log 2 x
    obtain ⟨k,⟨n,t,h⟩,e⟩ := (a.and_eventually
      ((tendsto_pow_atTop_nhds_zero_of_lt_one p.le l).eventually
        (gt_mem_nhds (by positivity : (0:ℝ) < 1/4^b)))).exists
    exact score_certificate (h.trans e) z (Nat.lt_pow_succ_log_self (by decide) x)
  by_contra! b
  obtain ⟨k,⟨n,t,h⟩,e⟩ := (a.and_eventually (untested_large p b)).exists
  exact e.not_ge ((block_floor le_rfl n t).trans h.le)

theorem score_speed_iff (p : 0 < r) (l : r < 1) :
    (∃ᶠ k in atTop, ∃ n t, score k n t < r^k) ↔ CollatzConjecture ∧ rate/4 ≤ r := by
  refine ⟨score_necessary p l,fun ⟨c,h⟩ => ?_⟩
  apply Eventually.frequently
  filter_upwards [score_critical c] with k b
  obtain ⟨t,e⟩ := b.exists
  exact ⟨_,_,e.trans_le (pow_le_pow_left₀ (div_nonneg rate_pos.le (by norm_num)) h k)⟩

end
end Descent
end ConjectureLab.Collatz

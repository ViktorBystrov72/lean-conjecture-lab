module

public import ConjectureLab.CollatzCurveDepth
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Bounds on cycles from a decay rate along powers of two

A depth cutoff and a threshold for logarithmic separation
suffice. Both thresholds are kept explicit. A rate along powers
of two also rules out escape without any logarithm hypothesis.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CurveBounds

noncomputable section

open Periods Filter CycleRows OddMass

variable {n p d j k : ℕ} {δ β : ℝ}

def Decays (β : ℝ) := Tendsto (fun j : ℕ => scaledRow β (2^j)) atTop (nhds 0)

theorem Decays.no_escape (r : Decays β) (h : 0 ≤ β) : NoEscape := by
  apply mass_zero_iff.mp
  have le (j : ℕ) : row (2^j) ≤ scaledRow β (2^j) :=
    le_mul_of_one_le_left (row_nonneg _) (Real.one_le_rpow
      (by exact_mod_cast (Nat.two_pow_pos j : 1 ≤ 2^j)) h)
  have e := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := (0:ℝ))) r (fun _ => row_nonneg _) le
  exact tendsto_nhds_unique (row_limit.comp dyadic_depth) e

def BoundedDepth (k : ℕ) :=
  ∀ n p : ℕ, Periods.Lap n p → depth p (oddSteps p n) < 2^k

theorem bounded_of_scales {m : ℕ}
    (hd : 0 ≤ δ) (rate : 1-(2+δ)⁻¹ ≤ β)
    (separation : ∀ p ≥ m, ∀ u : ℕ, 1 ≤ (p:ℝ)^(1+δ) * |gap p u|)
    (size : 16*m^16 ≤ 2^k)
    (rows : ∀ j ≥ k, 8*Real.exp 268 * scaledRow β (2^j) < 1) :
    BoundedDepth k := by
  intro n p h
  by_contra! bad
  have s : k ≤ sample p (oddSteps p n) := Nat.le_log_of_pow_le (by decide) bad
  have mp := large_period h (sampled h) (size.trans (Nat.pow_le_pow_right (by decide) s))
  exact (rows _ s).not_ge (lower_at_depth h (sampled h) hd (separation p mp _) rate)

theorem Decays.bound (r : Decays β) (hd : 0 ≤ δ) (rate : 1-(2+δ)⁻¹ ≤ β)
    (h : exponent alpha < ((2+δ:ℝ) : EReal)) :
    ∃ k, BoundedDepth k := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (gap_lower h)
  have s := (show Tendsto (fun j : ℕ => scaledRow β (2^j)) atTop (nhds 0) from r).const_mul
    (8*Real.exp 268)
  rw [mul_zero] at s
  obtain ⟨k,low⟩ := eventually_atTop.mp
    (s.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  let l := max k (16*m^16)
  have size : 16*m^16 ≤ 2^l := (le_max_right _ _).trans Nat.lt_two_pow_self.le
  exact ⟨l,bounded_of_scales hd rate hm size fun i hi => low i ((le_max_left _ _).trans hi)⟩

theorem exponent_obstruction (r : Decays β) (hd : 0 ≤ δ) (rate : 1-(2+δ)⁻¹ ≤ β)
    (unbounded : ¬ ∃ k, BoundedDepth k) : ((2+δ:ℝ) : EReal) ≤ exponent alpha :=
  le_of_not_gt fun h => unbounded (r.bound hd rate h)

end
end CurveBounds
end ConjectureLab.Collatz

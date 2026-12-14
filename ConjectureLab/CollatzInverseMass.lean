module

public import ConjectureLab.CollatzInverseRenewal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Summability at every fixed positive target prime to three

The weight at depth d is the maximum of 3^d / 2^t over all paths
to the prescribed target. Bounds for first arrivals give convergence
even on a cycle, where one lap has slope strictly below one.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace InverseMass
open Finset

noncomputable section

open Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

/-- Includes the empty path at depth zero. -/
def total (y : ℕ) : ℝ := ∑' d, best y d

theorem transient_sum (unit : ¬3 ∣ y) (tr : y ∉ Periods.periodicPoints)
    (low : Floor (32^k) y) (s : Finset ℕ) :
    ∑ i ∈ s, best y i ≤ 2600*(y : ℝ)*(243/256:ℝ)^k := by
  simpa only [fun i => initial_eq (transient_fresh unit tr i)] using initial_sum unit low s

theorem Circuit.bound (c : Circuit y p u) (unit : ¬3 ∣ y)
    (low : Floor (32^k) y) (n : ℕ) :
    ∑ i ∈ range n, best y i ≤ 2600*(y : ℝ)*(243/256:ℝ)^k/(1-gain p u) := by
  have h := sum_le_sum (s := range n) fun i _ => c.renew unit i
  rw [sum_add_distrib] at h
  rw [le_div_iff₀ (sub_pos.mpr (c.below unit))]
  linarith only [h,initial_sum unit low (range n),extension_sum y p u n]

theorem converges (unit : ¬3 ∣ y) : Summable (best y) := by
  have floor : Floor (32^0) y := floor_one unit
  by_cases per : y ∈ Periods.periodicPoints
  · obtain ⟨p,u,c⟩ := has_circuit per
    exact summable_of_sum_range_le (fun i => (best_pos _ _).le) (c.bound unit floor)
  exact summable_of_sum_range_le (fun i => (best_pos _ _).le)
    (fun i => transient_sum unit per floor (range i))

theorem transient_total (unit : ¬3 ∣ y) (tr : y ∉ Periods.periodicPoints)
    (low : Floor (32^k) y) :
    total y ≤ 2600*(y : ℝ)*(243/256:ℝ)^k :=
  le_of_tendsto (converges unit).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun i => transient_sum unit tr low (range i))

theorem Circuit.total_bound (c : Circuit y p u) (unit : ¬3 ∣ y)
    (low : Floor (32^k) y) :
    total y ≤ 2600*(y : ℝ)*(243/256:ℝ)^k/(1-gain p u) :=
  le_of_tendsto (converges unit).hasSum.tendsto_sum_nat
    (Eventually.of_forall (c.bound unit low))

theorem total_dom (unit : ¬3 ∣ y) (d : ℕ) : best y d ≤ total y :=
  (converges unit).le_tsum d fun _ _ => (best_pos _ _).le

theorem total_one (unit : ¬3 ∣ y) : 1 ≤ total y := by
  simpa using total_dom unit 0

theorem total_pos (unit : ¬3 ∣ y) : 0 < total y := lt_of_lt_of_le zero_lt_one (total_one unit)

/-- The excess time over the critical slope tends to infinity
at every fixed target. The bound on d can depend on that target. -/
theorem fixed_target (unit : ¬3 ∣ y) (B : ℕ) :
    ∃ N, ∀ d ≥ N, B*3^d < 2^(cost d y) := by
  have h := ((converges unit).tendsto_atTop_zero.const_mul (B : ℝ))
  rw [mul_zero] at h
  obtain ⟨N,a⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  refine ⟨N,fun d le => ?_⟩
  have b : (B : ℝ)*best y d < 1 := a d le
  rw [best,gain,← mul_div_assoc,div_lt_one (by positivity)] at b
  exact_mod_cast b

end
end InverseMass
end ConjectureLab.Collatz

module

public import ConjectureLab.CollatzMixedDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Limits at a fixed separation of the depths

The normalized product has a positive limit at every fixed
separation. This follows by polarization from two second moments
and a contracting squared distance. The limits are summable.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace MixedSlopes
open Finset

noncomputable section

open SlopeLaw InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def distLimit (d : ℕ) : ℝ := ⨅ n : ℕ, distance (n+1) (d+(n+1))

theorem dist_converges (d : ℕ) :
    Tendsto (fun i => distance i (d+i)) atTop (nhds (distLimit d)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_atTop_ciInf
  · exact antitone_nat_of_succ_le fun i => contract (Nat.succ_pos i) (Nat.le_add_left _ _)
  refine ⟨0,?_⟩
  rintro _ ⟨i,rfl⟩
  exact distance_nonneg _ _

theorem polarization (pi : 0 < i) (d : ℕ) :
    pair i d = (square i + square (d+i) - distance i (d+i))/2 := by
  have e : expect (d+i) (fun y => gap i (d+i) y + 2*(best y i * best y (d+i))) =
      expect (d+i) (fun y => best y i ^ 2 + best y (d+i) ^ 2) := by
    congr 1
    funext y
    unfold gap
    ring
  rw [expect_add,expect_scale,expect_add,slope_square pi (Nat.le_add_left i d),
    slope_square (pi.trans_le (Nat.le_add_left _ _)) le_rfl] at e
  unfold distance pair
  linarith only [e]

def corr (d : ℕ) : ℝ := (SlopeLaw.limit + SlopeLaw.limit - distLimit d)/2

theorem corr_converges (d : ℕ) :
    Tendsto (fun i => pair i d) atTop (nhds (corr d)) := by
  have h : Tendsto (fun i => square (d+i)) atTop (nhds SlopeLaw.limit) := by
    simpa only [Nat.add_comm d] using (tendsto_add_atTop_iff_nat d).mpr converges_square
  apply Tendsto.congr' _ (((converges_square.add h).sub (dist_converges d)).div_const 2)
  exact eventually_atTop.2 ⟨1,fun _ p => (polarization p d).symm⟩

theorem corr_zero : corr 0 = SlopeLaw.limit :=
  tendsto_nhds_unique (corr_converges 0) (by simp_rw [pair_zero]; exact converges_square)

theorem corr_le (d : ℕ) : corr d ≤ 23*decay^d :=
  le_of_tendsto (corr_converges d) (eventually_atTop.2 ⟨1,fun _ p => pair_bound p d⟩)

theorem corr_lower (pd : 0 < d) : SlopeLaw.limit * mean d ≤ corr d :=
  le_of_tendsto_of_tendsto (converges_square.mul_const (mean d)) (corr_converges d)
    (eventually_atTop.2 ⟨1,fun _ p => pair_lower p pd⟩)

theorem mean_pos (pd : 0 < d) : 0 < mean d := by
  have v : 1 ∈ units d :=
    mem_filter.mpr ⟨mem_range.mpr (one_lt_pow₀ (by decide) pd.ne'),by decide⟩
  exact div_pos (sum_pos (fun _ _ => best_pos _ _) ⟨1,v⟩) (by positivity)

theorem corr_pos (d : ℕ) : 0 < corr d := by
  rcases Nat.eq_zero_or_pos d with rfl | pd
  · rw [corr_zero]
    exact SlopeLaw.limit_pos
  exact (mul_pos SlopeLaw.limit_pos (mean_pos pd)).trans_le (corr_lower pd)

theorem corr_summable : Summable corr :=
  Summable.of_nonneg_of_le (fun d => (corr_pos d).le) corr_le
    ((summable_geometric_of_lt_one decay_pos.le decay_lt).mul_left _)

end
end MixedSlopes
end ConjectureLab.Collatz

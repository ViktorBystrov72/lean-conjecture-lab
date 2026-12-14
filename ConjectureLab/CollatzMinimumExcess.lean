module

public import ConjectureLab.CollatzMinimumResidues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Reciprocal mass after nine occurrences

Use the half-open interval [N,D). Every occurrence after the
ninth of the same odd target contributes its reciprocal again.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def visits (N D y : ℕ) := (Ico N D).filter fun i => target i = y

def extra (N D y : ℕ) := (visits N D y).card - 9

def overflow (N D : ℕ) : ℝ := ∑ y ∈ seen D, (extra N D y:ℝ) * (1/(y:ℝ))

theorem visits_mem : i ∈ visits N D y ↔ N ≤ i ∧ i < D ∧ target i = y := by
  simp [visits,and_assoc]

theorem extra_pos : 0 < extra N D y ↔ 10 ≤ (visits N D y).card := by
  unfold extra
  omega

theorem split_target (N D : ℕ) :
    ∑ i ∈ Ico N D, 1/(target i:ℝ) =
      ∑ y ∈ seen D, ((visits N D y).card:ℝ) * (1/(y:ℝ)) := by
  have a (i) (m : i ∈ Ico N D) : target i ∈ seen D :=
    mem_seen.mpr ⟨i,(mem_Ico.mp m).2,rfl⟩
  rw [← sum_fiberwise_of_maps_to a]
  refine sum_congr rfl fun y _ => ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun i h => by rw [(mem_filter.mp h).2]

theorem charge_limit (N D : ℕ) :
    ∑ i ∈ Ico N D, 1/(target i:ℝ) ≤
      9 * (∑ y ∈ seen D, 1/(y:ℝ)) + overflow N D := by
  rw [split_target,overflow,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (by unfold extra; omega : (visits N D y).card ≤ 9 + extra N D y)

theorem prefix_charge (N : ℕ) : ∑ i ∈ range N, 1/(target i:ℝ) ≤ N := by
  calc
    _ ≤ ∑ _i ∈ range N, (1:ℝ) := sum_le_sum fun i _ =>
      div_le_self (by norm_num) (by exact_mod_cast target_pos i)
    _ = _ := by simp

theorem excess_bound (l : N ≤ D) (a : 32^k ≤ normalized D)
    (b : normalized D < 32^(k+1)) :
    3*k*(log 32-log 31) ≤ (N:ℝ)+21+9*(∑' j, bill j)+overflow N D := by
  have h := log_budget D
  rw [← sum_range_add_sum_Ico _ l] at h
  have t := log_le_log (by positivity) a
  rw [log_pow] at t
  linarith only [h,t,prefix_charge N,charge_limit N D,distinct_cost b]

end
end Minima
end ConjectureLab.Collatz

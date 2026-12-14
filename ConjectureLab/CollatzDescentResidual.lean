module

public import ConjectureLab.CollatzDescentFast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Summing the long paths above a lower cutoff

Charge paths that stay above their source for at least its
binary length to a single convergent series. Its residual
tends to zero independently of the chosen exit height.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

def criticalWeight := weight exponent (test 1)

theorem weight_ok : Summable criticalWeight := (barrier_one exponent).mpr le_rfl

theorem weight_nonneg (x : ℕ) : 0 ≤ criticalWeight x := weight_pos _ (test_nonneg _) _

def residual (M : ℕ) := ∑' x, criticalWeight x - ∑ x ∈ range M, criticalWeight x

theorem residual_nonneg (M : ℕ) : 0 ≤ residual M :=
  sub_nonneg.mpr (weight_ok.sum_le_tsum _ fun x _ => weight_nonneg x)

theorem residual_limit : Tendsto residual atTop (nhds 0) := by
  have a := weight_ok.hasSum.tendsto_sum_nat
  have e := a.const_sub (∑' x, criticalWeight x)
  rw [sub_self] at e
  exact e

theorem residual_bound (b : ∀ x ∈ S, M ≤ x) : ∑ x ∈ S, criticalWeight x ≤ residual M := by
  have h : Disjoint S (range M) :=
    disjoint_left.mpr fun x hx h => (mem_range.mp h).not_ge (b x hx)
  rw [residual,le_sub_iff_add_le,← sum_union h]
  exact weight_ok.sum_le_tsum _ (fun i _ => weight_nonneg i)

def saving := 2-exponent

theorem saving_gt : 1 < saving := by unfold saving; linarith only [exponent_lt]

theorem saving_pos : 0 < saving := zero_lt_one.trans saving_gt

theorem slow_le (p : 0 < M) (b : M ≤ x) (h : Stays (Nat.log 2 x) x) :
    Flux.supply x ≤ criticalWeight x / (M:ℝ)^saving := by
  have a := p.trans_le b
  have g : 0 < (x:ℝ) := by positivity
  have e : criticalWeight x / (x:ℝ)^saving = 1/(x:ℝ)^2 := by
    rw [criticalWeight,weight,ite_eq_right a.ne',(test_one a).mpr h,mul_one,
      ← Real.rpow_sub g,saving,show -exponent-(2-exponent) = -(↑(2:ℕ):ℝ) by norm_num; ring,
      Real.rpow_neg g.le,Real.rpow_natCast,one_div]
  refine le_trans ?_ (div_le_div_of_nonneg_left (weight_nonneg x) (by positivity)
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr b) saving_pos.le))
  rw [e,Flux.supply]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [g])

theorem fast_sum (b : ∀ x ∈ S, x ≤ B) :
    ∑ x ∈ S, fast B x ≤ (Nat.log 2 B+1:ℝ) * (8/3/((B:ℝ)+1)) := by
  have l : S ⊆ range (2^(Nat.log 2 B+1)) := fun x hx =>
    mem_range.mpr ((b x hx).trans_lt (Nat.lt_pow_succ_log_self (by decide) _))
  refine (sum_le_sum_of_subset_of_nonneg l (fun i _ _ => fast_nonneg _ _)).trans ?_
  rw [regroup,show fast B 0 = 0 by simp [fast],zero_add]
  refine (sum_le_sum (fun k _ => fast_block B k)).trans_eq ?_
  simp

end
end Descent
end ConjectureLab.Collatz

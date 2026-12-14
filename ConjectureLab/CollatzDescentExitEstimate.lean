module

public import ConjectureLab.CollatzDescentPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A finite deficit bound from the least crossing start

The bound splits into a logarithmic number of early charges
and a tail of the critical series. The lower cutoff M may be
any positive integer up to the least start that ever exits.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Descent

noncomputable section

open Finset Filter Peaks

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M : ℕ} {S : Finset ℕ}

open Flux

def rapid (B : ℕ) : ℝ := (1 + (Nat.log 2 B+1:ℝ)*(8/3)) / (B+1:ℝ)

theorem rapid_nonneg (B : ℕ) : 0 ≤ rapid B := by unfold rapid; positivity

theorem exit_estimate (p : 0 < M) (b : M ≤ least B) :
    optimum B ≤ rapid B + residual M / (M:ℝ)^saving := by
  obtain ⟨f,j,h⟩ := source_family B
  let S := (outward B).image f
  have l : ∀ z ∈ S, M ≤ z := by
    intro z m
    obtain ⟨x,a,rfl⟩ := mem_image.mp m
    exact b.trans (h x a).bounds.1
  have u : ∀ z ∈ S, z ≤ B := by
    intro z m
    obtain ⟨x,a,rfl⟩ := mem_image.mp m
    exact (h x a).bounds.2
  have a := sum_le_sum fun y hy => (h y hy).pay p b
  rw [← sum_image (f := fun z => fast B z + criticalWeight z / (M:ℝ)^saving) j,
      sum_add_distrib,← sum_div] at a
  rw [optimum_eq,rapid,add_div,mul_div_assoc]
  linarith only [a,fast_sum u,div_le_div_of_nonneg_right (residual_bound l)
    (show 0 ≤ (M:ℝ)^saving by positivity)]

theorem least_estimate (B : ℕ) :
    optimum B ≤ rapid B + residual (least B) / (least B:ℝ)^saving :=
  exit_estimate (least_pos B) le_rfl

theorem explicit_bound (p : 0 < M) (b : M ≤ least B) :
    optimum B ≤ rapid B + ((1-fee 2 critical)/charge 2 critical) / (M:ℝ)^saving := by
  refine (exit_estimate p b).trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_
    (by positivity)))
  exact (sub_le_self _ (sum_nonneg fun i _ => weight_nonneg i)).trans barrier_total

end
end Descent
end ConjectureLab.Collatz

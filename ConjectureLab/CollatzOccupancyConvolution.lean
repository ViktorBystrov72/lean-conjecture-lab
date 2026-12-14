module

public import ConjectureLab.CollatzOccupancyRecursion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Bound all the repeated contractions together

Reorder the triangular sum by the width lost. For a fixed
loss, subtraction is injective on the indices still present.
No interchange of infinite sums is required.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Occupancy

noncomputable section

open Finset Filter Descent Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}

theorem partial_shift (j N : ℕ) :
    ∑ k ∈ (range N).filter (fun k => j ≤ k), density (k-j) ≤
      ∑ k ∈ range N, density k := by
  let s := (range N).filter (fun k => j ≤ k)
  have inj : Set.InjOn (fun k => k-j) ↑s := by
    intro x hx y hy e
    have b := (mem_filter.mp hx).2
    have c := (mem_filter.mp hy).2
    dsimp only at e
    omega
  have sub : s.image (fun k => k-j) ⊆ range N := by
    intro u hu
    obtain ⟨k,l,rfl⟩ := mem_image.mp hu
    exact mem_range.mpr ((Nat.sub_le _ _).trans_lt (mem_range.mp (mem_filter.mp l).1))
  have e := sum_le_sum_of_subset_of_nonneg (f := density) sub
    (fun i _ _ => density_nonneg i)
  rw [sum_image inj] at e
  exact e

theorem row_expand {N : ℕ} (h : k < N) (n : ℕ) :
    ∑ j ∈ losses n k, kernel j * density (k-j) =
      ∑ j ∈ losses n N, if j ≤ k then kernel j * density (k-j) else 0 := by
  rw [← sum_filter]
  have e : (losses n N).filter (fun j => j ≤ k) = losses n k := by
    ext j
    simp only [losses,mem_filter,mem_range]
    omega
  rw [e]

theorem repeated (n N : ℕ) :
    ∑ k ∈ range N, ∑ j ∈ losses n k, kernel j * density (k-j) ≤
      (∑ j ∈ losses n N, kernel j) * ∑ k ∈ range N, density k := by
  rw [sum_congr rfl (fun k h => row_expand (mem_range.mp h) n),sum_comm,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_filter,← mul_sum]
  exact mul_le_mul_of_nonneg_left (partial_shift j N) (kernel_nonneg j)

end
end Occupancy
end ConjectureLab.Collatz

module

public import ConjectureLab.CollatzOccupancyConvolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Summability of the worst translated label counts

The maximum is taken anew for each binary width, including
the choice of the common observation time. Its normalized
series still converges with a factor (k+1)^(1/4).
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

theorem partial_bound (hn : 3 ≤ n)
    (lowCost : ∀ k, ∑ j ∈ losses n k, kernel j ≤ 1/2) (N : ℕ) :
    ∑ k ∈ range N, density k ≤ 2 * ((∑' k, term k) / (barrier n)^above) := by
  have b := sum_le_sum (s := range N) (fun k _ => recurrence hn k)
  rw [sum_add_distrib,← sum_div] at b
  have d := (repeated n N).trans (mul_le_mul_of_nonneg_right (lowCost N)
    (sum_nonneg (fun i _ => density_nonneg i)))
  have e := div_le_div_of_nonneg_right
    (term_summable.sum_le_tsum (range N) (fun i _ => term_nonneg i))
    (rpow_nonneg (barrier_pos n).le above)
  linarith only [b,d,e]

theorem density_summable : Summable density := by
  obtain ⟨n,hn,l⟩ := kernel_small
  exact summable_of_sum_range_le density_nonneg (partial_bound hn l)

open Periods.Intervals

theorem labelled_bound (h : long k H) (a : Inside B k S) :
    normal k * (S.image (label H)).card ≤ density k := by
  have onto : Set.SurjOn (label H) ↑S ↑(S.image (label H)) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact ⟨_,hy,rfl⟩
  obtain ⟨s,u,e,b⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ onto
  rw [← b,card_image_of_injOn e]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (capacity_bound h (a.subset u) e))
    (normal_pos _).le

theorem uniform_labels {bounds times : ℕ → ℕ} {sets : ℕ → Finset ℕ}
    (h : ∀ k, long k (times k)) (a : ∀ k, Inside (bounds k) k (sets k)) :
    Summable (fun k => normal k * ((sets k).image (label (times k))).card) :=
  Summable.of_nonneg_of_le (fun k => mul_nonneg (normal_pos _).le (by positivity))
    (fun k => labelled_bound (h k) (a k)) density_summable

end
end Occupancy
end ConjectureLab.Collatz

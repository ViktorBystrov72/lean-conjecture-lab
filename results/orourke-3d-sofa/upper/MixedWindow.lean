import Mathlib.Order.Interval.Set.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

open Set

namespace OrourkeSofa

/-- A section covered by two windows has the mixed cover used at two poses.
The left window of the first pose must meet the right window of the second
if the two removed windows are too short to carry the whole section. -/
theorem mixed_window_band
    (fiber : Set ℝ) (l₁ r₁ l₂ r₂ a₁ b₁ a₂ b₂ u : ℝ)
    (size : Set ℝ → ℝ)
    (monotone_size : Monotone size)
    (union_size : ∀ A B, size (A ∪ B) ≤ size A + size B)
    (outer_size : size (Icc l₁ r₂) = max 0 (r₂ - l₁))
    (first_removed_size : size (Icc (r₁ - b₁) r₁) = b₁)
    (second_removed_size : size (Icc l₂ (l₂ + a₂)) = a₂)
    (middle_size : size (Icc (r₂ - b₂) (l₁ + a₁)) = max 0 (l₁ + a₁ - (r₂ - b₂)))
    (nonneg_b₁ : 0 ≤ b₁) (nonneg_a₂ : 0 ≤ a₂)
    (outer₁ : fiber ⊆ Icc l₁ r₁) (outer₂ : fiber ⊆ Icc l₂ r₂)
    (cover₁ : fiber ⊆ Icc l₁ (l₁ + a₁) ∪ Icc (r₁ - b₁) r₁)
    (cover₂ : fiber ⊆ Icc l₂ (l₂ + a₂) ∪ Icc (r₂ - b₂) r₂)
    (cutoff : b₁ + a₂ ≤ u) (tail : u < size fiber) :
    u < r₂ - l₁ ∧ r₂ - l₁ < a₁ + b₁ + a₂ + b₂ - u := by
  have h_outer : fiber ⊆ Icc l₁ r₂ := fun _ hx =>
    ⟨(outer₁ hx).1, (outer₂ hx).2⟩
  have h_range := monotone_size h_outer
  rw [outer_size] at h_range
  have h_cover : fiber ⊆
      (Icc (r₁ - b₁) r₁ ∪ Icc l₂ (l₂ + a₂)) ∪ Icc (r₂ - b₂) (l₁ + a₁) := by
    intro x hx
    rcases cover₁ hx with hleft | hright
    · rcases cover₂ hx with hnew_left | hnew_right
      · exact Or.inl (Or.inr hnew_left)
      · exact Or.inr ⟨hnew_right.1, hleft.2⟩
    · exact Or.inl (Or.inl hright)
  have h_cut := monotone_size h_cover
  have h_left := union_size (Icc (r₁ - b₁) r₁) (Icc l₂ (l₂ + a₂))
  have h_total := union_size
    (Icc (r₁ - b₁) r₁ ∪ Icc l₂ (l₂ + a₂)) (Icc (r₂ - b₂) (l₁ + a₁))
  rw [first_removed_size, second_removed_size] at h_left
  rw [middle_size] at h_total
  constructor
  · rcases le_total 0 (r₂ - l₁) with h | h
    · rw [max_eq_right h] at h_range
      linarith
    · rw [max_eq_left h] at h_range
      exfalso
      linarith
  · rcases le_total 0 (l₁ + a₁ - (r₂ - b₂)) with h | h
    · rw [max_eq_right h] at h_total
      linarith
    · rw [max_eq_left h] at h_total
      exfalso
      linarith

/-- Two intervals constraining the same leftmost point give a band for
the difference of the left endpoints. A reflected argument applies to right endpoints. -/
theorem shared_endpoint_band (l₁ l₂ m s₁ s₂ u len : ℝ)
    (first_left : l₁ ≤ m) (second_left : l₂ ≤ m)
    (first_right : m ≤ l₁ + s₁ - len) (second_right : m ≤ l₂ + s₂ - len)
    (tail : u < len) : u - s₁ < l₁ - l₂ ∧ l₁ - l₂ < s₂ - u := by
  constructor <;> linarith

#print axioms mixed_window_band
#print axioms shared_endpoint_band

end OrourkeSofa

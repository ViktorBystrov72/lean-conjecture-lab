import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set

namespace OrourkeSofa

/-- Reversing the material coordinate interchanges the two end windows. -/
theorem reflected_end_windows (s D a b : ℝ) :
    (D - s ≤ a ∨ D - b ≤ D - s) ↔ (s ≤ b ∨ D - a ≤ s) := by
  constructor
  · rintro (h | h)
    · right
      linarith
    · left
      linarith
  · rintro (h | h)
    · right
      linarith
    · left
      linarith

/-- The full paired span at length 2.14 is less than four when the
absolute pitch is at most one tenth. -/
theorem two_wing_span_margin :
    ((107/100 : ℝ)/(4-107/100))^2 < (99/100)*(107/100 : ℝ)^2-1 := by
  norm_num

/-- A material point cannot cross a continuous separator while remaining
in the union of the two windows. -/
theorem no_window_switch
    (fiber : Set ℝ) (t₀ t₁ : ℝ) (L R a b : ℝ → ℝ)
    (times : t₀ ≤ t₁)
    (gap : ∀ t ∈ Icc t₀ t₁, L t + a t < R t - b t)
    (continuous_separator : ContinuousOn (fun t => (L t + a t + (R t - b t)) / 2)
      (Icc t₀ t₁))
    (windows : ∀ t ∈ Icc t₀ t₁,
      fiber ⊆ Icc (L t) (L t + a t) ∪ Icc (R t - b t) (R t)) :
    fiber ⊆ Icc (R t₀ - b t₀) (R t₀) ∪ Icc (L t₁) (L t₁ + a t₁) := by
  intro x hx
  rcases windows t₀ (left_mem_Icc.mpr times) hx with hleft | hright
  · rcases windows t₁ (right_mem_Icc.mpr times) hx with hleft' | hright'
    · exact Or.inr hleft'
    · exfalso
      have hstart := gap t₀ (left_mem_Icc.mpr times)
      have hlast := gap t₁ (right_mem_Icc.mpr times)
      have hxstart : x ≤ (L t₀ + a t₀ + (R t₀ - b t₀)) / 2 := by
        linarith [hleft.2]
      have hxlast : (L t₁ + a t₁ + (R t₁ - b t₁)) / 2 ≤ x := by
        linarith [hright'.1]
      obtain ⟨t, ht, heq⟩ := intermediate_value_Icc' times continuous_separator ⟨hxlast, hxstart⟩
      have hgap := gap t ht
      change (L t + a t + (R t - b t)) / 2 = x at heq
      rcases windows t ht hx with hl | hr
      · linarith [hl.2]
      · linarith [hr.1]
  · exact Or.inl hright

/-- If a fixed section has larger span than the sum of both window lengths,
their gap persists on the time interval. Every point is then in the right
window at the first time or in the left window at the last time. -/
theorem separated_window_cover
    (fiber : Set ℝ) (t₀ t₁ x₀ x₁ D : ℝ) (L R a b : ℝ → ℝ)
    (times : t₀ ≤ t₁) (left : x₀ ∈ fiber) (right : x₁ ∈ fiber)
    (long : D < x₁ - x₀)
    (continuous_left : ContinuousOn L (Icc t₀ t₁))
    (continuous_right : ContinuousOn R (Icc t₀ t₁))
    (continuous_a : ContinuousOn a (Icc t₀ t₁))
    (continuous_b : ContinuousOn b (Icc t₀ t₁))
    (outer : ∀ t ∈ Icc t₀ t₁, fiber ⊆ Icc (L t) (R t))
    (windows : ∀ t ∈ Icc t₀ t₁,
      fiber ⊆ Icc (L t) (L t + a t) ∪ Icc (R t - b t) (R t))
    (length_bound : ∀ t ∈ Icc t₀ t₁, a t + b t ≤ D) :
    fiber ⊆ Icc (R t₀ - b t₀) (R t₀) ∪ Icc (L t₁) (L t₁ + a t₁) := by
  have gap (t : ℝ) (ht : t ∈ Icc t₀ t₁) : L t + a t < R t - b t := by
    have hl := (outer t ht left).1
    have hr := (outer t ht right).2
    have hlen := length_bound t ht
    linarith
  exact no_window_switch fiber t₀ t₁ L R a b times gap
    (((continuous_left.add continuous_a).add (continuous_right.sub continuous_b)).div_const 2)
    windows

/-- Rational checks for the three chord-centered disks and their length cutoff. -/
theorem bridge_disk_bounds :
    3 < Real.sqrt 15 - 43/50 ∧
    3 < Real.sqrt 364 / 5 - 321/400 ∧
    3 < Real.sqrt 14 - (7/20) * Real.sqrt 2 - 493/2000 ∧
    (15 : ℝ) / Real.sqrt 35 < 51/20 ∧
    (1 : ℝ)/25 < 3*(6/25)^2/4 ∧
    (1 : ℝ)/25 < 3*(9/50)^2/2 ∧
    (1 : ℝ)/25 < 3*(29/250)^2 := by
  have fifteen : (387/100 : ℝ) < Real.sqrt 15 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have large : (381/20 : ℝ) < Real.sqrt 364 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have fourteen : (37416/10000 : ℝ) < Real.sqrt 14 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have two : Real.sqrt 2 < (14143/10000 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have thirtyFive : (59/10 : ℝ) < Real.sqrt 35 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨by linarith, by linarith, by linarith, ?_, by norm_num, by norm_num, by norm_num⟩
  have positive : 0 < Real.sqrt 35 := by linarith
  apply (div_lt_iff₀ positive).mpr
  linarith

/-- Product of the two window lengths at a root of their total length. -/
theorem line_root_product (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (unit : a^2+b^2=(a*b)^2) : a*b = Real.sqrt (1+(a+b)^2)-1 := by
  have square : (a*b+1)^2 = 1+(a+b)^2 := by nlinarith only [unit]
  have hn : 0 ≤ a*b+1 := by linarith [mul_nonneg ha hb]
  rw [← square, Real.sqrt_sq hn]
  ring

/-- Radius and distance comparisons in the four-disk obstruction. -/
theorem four_disk_constants :
    (2 : ℝ)*(27/100)^2 < (77/200)^2 ∧
    (1+77/200 : ℝ)^2 < (15+2*(23/50)^2)/8 ∧
    (2 : ℝ)*(3/10)^2 < (3/5)^2 ∧
    (32/100 : ℝ)^2+(31/100)^2 < (23/50)^2 ∧
    (43/100 : ℝ)^2+(57/100)^2 < (72/100)^2 ∧
    (17/50 : ℝ) < (43/100)*(57/100)/(72/100) ∧
    (433/100 : ℝ)^2 < (445/100)^2-1 ∧
    (479/100 : ℝ)^2 < (49/10)^2-1 ∧
    (1+23/50 : ℝ) < (17/50)*(433/100) ∧
    (1+3/5 : ℝ) < (17/50)*(479/100) ∧
    (1+3/5 : ℝ) < 4*(43/100) := by
  norm_num

#print axioms reflected_end_windows
#print axioms two_wing_span_margin
#print axioms no_window_switch
#print axioms separated_window_cover
#print axioms bridge_disk_bounds
#print axioms line_root_product
#print axioms four_disk_constants

end OrourkeSofa

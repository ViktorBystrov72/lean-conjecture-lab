import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A two-wall test for the independent double-screw replay

The index set in the application consists of four controls times eight
corners. The coordinates are lower bounds for two signed distances.
The weights may include both material and Bernstein weights.
-/

namespace OrourkeSofa.Replay

variable {ι : Type*} (s : Finset ι) (f g : ι → ℝ)

/-- A pair with a failed determinant supplies an explicit obstruction. -/
theorem obstructing_pair (a b c d : ℝ) (ha : a < 0) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : d < 0) (h : b*c < a*d) :
    0 < c-d ∧ 0 < b-a ∧ (c-d)*a + (b-a)*c < 0 ∧ (c-d)*b + (b-a)*d < 0 := by
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The pair tests give one inequality for every corner at every control. -/
theorem separator
    (h : ∀ i ∈ s, 0 ≤ f i ∨ 0 ≤ g i)
    (pairs : ∀ i ∈ s, ∀ j ∈ s, f i < 0 → g j < 0 → f i * g j ≤ g i * f j) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a+b ∧ ∀ j ∈ s, 0 ≤ a*f j + b*g j := by
  by_cases hx : ∃ i ∈ s, f i < 0
  · obtain ⟨i,hi,hm⟩ := Finset.exists_max_image _
      (fun j => -f j / (g j - f j)) (Finset.filter_nonempty_iff.mpr hx)
    obtain ⟨his,hi'⟩ := Finset.mem_filter.mp hi
    have gi : 0 ≤ g i := (h i his).resolve_left (not_le.mpr hi')
    refine ⟨g i, -f i, gi, neg_nonneg.mpr hi'.le, by linarith, ?_⟩
    intro j hj
    by_cases fj : f j < 0
    · have gj : 0 ≤ g j := (h j hj).resolve_left (not_le.mpr fj)
      have q := (div_le_div_iff₀ (sub_pos.mpr (fj.trans_le gj))
        (sub_pos.mpr (hi'.trans_le gi))).mp (hm j (Finset.mem_filter.mpr ⟨hj,fj⟩))
      linarith only [q]
    · by_cases gj : g j < 0
      · linarith only [pairs i his j hj hi' gj]
      · exact add_nonneg (mul_nonneg gi (le_of_not_gt fj))
          (mul_nonneg (neg_nonneg.mpr hi'.le) (le_of_not_gt gj))
  · refine ⟨1,0,zero_le_one,le_rfl,by norm_num,?_⟩
    intro j hj
    simpa using (le_of_not_gt (fun hfj => hx ⟨j,hj,hfj⟩) : 0 ≤ f j)

/-- Every nonnegative combination satisfies the wall disjunction, even
after replacing the two coordinates by larger actual distances. -/
theorem covered
    (h : ∀ i ∈ s, 0 ≤ f i ∨ 0 ≤ g i)
    (pairs : ∀ i ∈ s, ∀ j ∈ s, f i < 0 → g j < 0 → f i * g j ≤ g i * f j)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (F G : ℝ)
    (hf : ∑ i ∈ s, w i * f i ≤ F) (hg : ∑ i ∈ s, w i * g i ≤ G) :
    0 ≤ F ∨ 0 ≤ G := by
  obtain ⟨a,b,ha,hb,hab,hc⟩ := separator s f g h pairs
  have hp : 0 ≤ a*F + b*G := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hf ha)
      (mul_le_mul_of_nonneg_left hg hb))
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i hi
    rw [show a*(w i*f i) + b*(w i*g i) = w i*(a*f i + b*g i) by ring]
    exact mul_nonneg (hw i hi) (hc i hi)
  by_contra! neg
  rcases lt_or_eq_of_le ha with hpos|hzero
  · linarith only [hp,mul_neg_of_pos_of_neg hpos neg.1,mul_nonpos_of_nonneg_of_nonpos hb neg.2.le]
  · have db : 0 < b := by linarith
    linarith only [hp,mul_neg_of_pos_of_neg db neg.2,mul_nonpos_of_nonneg_of_nonpos ha neg.1.le]

#print axioms obstructing_pair
#print axioms separator
#print axioms covered

end OrourkeSofa.Replay

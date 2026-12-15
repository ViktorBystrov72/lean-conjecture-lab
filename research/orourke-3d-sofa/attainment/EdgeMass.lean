import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Concentration at the ordered edges

The geometric construction of the two copies and the restriction on height
witnesses are in EDGE_MASS.md. Here the measures are the corresponding
restrictions of the single-contact law. The test functions are angular
derivatives, extended by zero off their respective types of comparison.
-/

open Set MeasureTheory Filter
noncomputable section

namespace OrourkeSofa.EdgeMass

/-- The interpolating angular velocity preserves a strict upper bound
on the first derivative, including at both ends of the join. -/
theorem join (a b c t : ℝ) (ha : a < c) (hb : b < c)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : (1-t)*a+t*b < c := by
  rcases ht.eq_or_lt with h | h
  · simp [← h, ha]
  · linarith only [mul_lt_mul_of_pos_left hb h,
      mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr ht')]

/-- In the reverse order a bounded ratio x/r costs nothing when the full
transverse comparison at the reference switch is used. -/
theorem bounded (a b l D c : ℝ) (ha : a ≤ 1) (hb : 1 ≤ b)
    (hl : 0 ≤ l) (h : D < c) : l*(a-b)+D < c := by
  exact add_lt_of_nonpos_of_lt
    (mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.mpr (ha.trans hb))) h

/-- Comparison with an old end maximizer of X, before passing to the limit.
The two errors in the height form and the error of near-minimality are
kept separate. -/
theorem unbounded (x E r y X Xm J Jm : ℝ) (hx : 0 < x) (hy : 0 ≤ y)
    (lo : y-x*X-E ≤ J) (hi : Jm ≤ -x*Xm+E) (near : J ≤ Jm+r) :
    Xm-X ≤ (2*E+r)/x := by
  rw [le_div_iff₀ hx]
  linarith only [lo, hi, near, hy]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The two nonnegative contributions to the partial tilt vanish separately
when their average total is zero. -/
theorem zero_terms {f g : Ω → ℝ} (hf : 0 ≤ᵐ[μ] f) (hg : 0 ≤ᵐ[μ] g)
    (hi : Integrable (fun k => f k + g k) μ)
    (bal : ∫ k, f k + g k ∂μ = 0) :
    ∀ᵐ k ∂μ, f k = 0 ∧ g k = 0 := by
  have nn : 0 ≤ᵐ[μ] (fun k => f k + g k) := by
    filter_upwards [hf,hg] with k a b using add_nonneg a b
  have zero := (integral_eq_zero_iff_of_nonneg_ae nn hi).mp bal
  filter_upwards [hf,hg,zero] with k a b c
  change 0 ≤ f k at a
  change 0 ≤ g k at b
  change f k + g k = 0 at c
  constructor <;> linarith only [a,b,c]

/-- The full-row disk forces strictly positive signed mass in the other
row. This uses just strict improvement on a set of positive measure. -/
theorem strict_moment {f g : Ω → ℝ} (hf : f ≤ᵐ[μ] 0) (hi : Integrable f μ)
    (disk : μ {k | f k < 0} ≠ 0)
    (bal : (∫ k, f k ∂μ) + (∫ k, g k ∂μ) = 0) : 0 < ∫ k, g k ∂μ := by
  have nn : 0 ≤ᵐ[μ] (fun k => -f k) := by
    filter_upwards [hf] with k a using neg_nonneg.mpr a
  have hn : (∫ k, -f k ∂μ) ≠ 0 := by
    intro z
    have ae := (integral_eq_zero_iff_of_nonneg_ae nn hi.neg).mp z
    apply disk
    change ∀ᵐ k ∂μ, -f k = 0 at ae
    rw [ae_iff] at ae
    apply measure_mono_null _ ae
    intro k h
    change f k < 0 at h
    exact (neg_pos.mpr h).ne'
  rw [integral_neg] at hn
  have hlt := lt_of_le_of_ne (integral_nonpos_of_ae hf) (mt neg_eq_zero.mpr hn)
  linarith only [bal,hlt]

/-- A positive contribution supported on countably many possible pairs
gives positive measure at a single ordered pair. The geometric argument
only needs four candidate pairs. -/
theorem pair_mass {g : Ω → ℝ} (p : Ω → ℝ × ℝ) (S : Set (ℝ × ℝ))
    (hs : S.Countable) (pos : 0 < ∫ k, g k ∂μ)
    (extreme : ∀ᵐ k ∂μ, 0 < g k → p k ∈ S ∧ (p k).2 < (p k).1) :
    ∃ a ∈ S, a.2 < a.1 ∧ μ {k | p k = a ∧ 0 < g k} ≠ 0 := by
  by_contra! h
  let U (a : ℝ × ℝ) := {k | p k = a ∧ 0 < g k ∧ a.2 < a.1}
  have null : μ (⋃ a ∈ S, U a) = 0 := by
    apply (measure_biUnion_null_iff hs).mpr
    intro a ha
    by_cases lt : a.2 < a.1
    · apply measure_mono_null _ (h a ha lt)
      intro k t
      exact ⟨t.1,t.2.1⟩
    · simp [U,lt]
  have avoid : ∀ᵐ k ∂μ, k ∉ ⋃ a ∈ S, U a := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using null
  apply pos.not_ge
  apply integral_nonpos_of_ae
  filter_upwards [avoid,extreme] with k no ok
  apply le_of_not_gt
  intro lt
  obtain ⟨mem,ord⟩ := ok lt
  exact no (mem_biUnion mem ⟨rfl,lt,ord⟩)

#print axioms join
#print axioms bounded
#print axioms unbounded
#print axioms zero_terms
#print axioms strict_moment
#print axioms pair_mass

end OrourkeSofa.EdgeMass

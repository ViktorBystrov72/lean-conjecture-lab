import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith

/-!
# A single probability for all infinitesimal variations

For a compact space of balanced packets, take the linear space of
packet work minus normalized volume derivatives. If each variation
admits a packet of nonnegative excess work, then a single probability
on packets integrates every excess to zero.
-/

open Set MeasureTheory
open scoped CompactlySupported ENNReal
noncomputable section

namespace OrourkeSofa.Pressure

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

theorem separator (M : Submodule ℝ C(K, ℝ))
    (h : ∀ g ∈ M, ∃ k, 0 ≤ g k) :
    ∃ L : StrongDual ℝ C(K, ℝ), L 1 = 1 ∧ Monotone L ∧ ∀ g ∈ M, L g = 0 := by
  let S := {g : C(K, ℝ) | ∀ k, g k < 0}
  have co : Convex ℝ S := by
    intro f hf g hg a b ha hb hab k
    change a * f k + b * g k < 0
    rcases ha.eq_or_lt with e|p
    · subst a
      simpa [show b = 1 by linarith] using hg k
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg p (hf k))
        (mul_nonpos_of_nonneg_of_nonpos hb (hg k).le)
  have op : IsOpen S := by
    simpa [S, MapsTo] using (ContinuousMap.isOpen_setOfPred_mapsTo
      (isCompact_univ (X := K)) (isOpen_Iio (a := (0 : ℝ))))
  have dj : Disjoint S (M : Set C(K, ℝ)) := by
    apply disjoint_left.mpr
    intro g hg gm
    obtain ⟨k,hk⟩ := h g gm
    exact hk.not_gt (hg k)
  obtain ⟨L,u,hS,hM⟩ := geometric_hahn_banach_open co op M.convex dj
  have u0 : u ≤ 0 := by simpa using hM _ M.zero_mem
  have ann (g : C(K, ℝ)) (hg : g ∈ M) : L g = 0 := by
    by_contra ne
    have hu := hM _ (M.smul_mem ((u-1) / L g) hg)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ ne] at hu
    linarith
  have pp (g : C(K, ℝ)) (hg : ∀ k, 0 < g k) : 0 < L g := by
    have hn := (hS (-g) (fun k => neg_neg_of_pos (hg k))).trans_le u0
    rwa [map_neg, neg_lt_zero] at hn
  have p1 : 0 < L 1 := pp _ (fun _ => zero_lt_one)
  have nn (g : C(K, ℝ)) (hg : ∀ k, 0 ≤ g k) : 0 ≤ L g := by
    by_contra! neg
    let t := -(L g) / L 1
    have pt : 0 < t := div_pos (neg_pos.mpr neg) p1
    have bad := pp (g + t • 1) (fun k => by
      change 0 < g k + t * 1
      linarith [hg k])
    rw [map_add,map_smul,smul_eq_mul,show t * L 1 = -L g from
      div_mul_cancel₀ _ p1.ne'] at bad
    linarith
  refine ⟨(L 1)⁻¹ • L, ?_, ?_, ?_⟩
  · exact inv_mul_cancel₀ p1.ne'
  · intro g f le
    have hs := nn (f-g) (fun k => sub_nonneg.mpr (le k))
    rw [map_sub,sub_nonneg] at hs
    exact mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr p1.le)
  · intro g hg
    simp [ann g hg]

variable [T2Space K] [MeasurableSpace K] [BorelSpace K]

theorem common_probability (M : Submodule ℝ C(K, ℝ))
    (h : ∀ g ∈ M, ∃ k, 0 ≤ g k) :
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ g ∈ M, ∫ k, g k ∂μ = 0 := by
  obtain ⟨L,h1,mo,ann⟩ := separator M h
  let F : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun g => L g.toContinuousMap
      map_add' := fun g f => L.map_add g.toContinuousMap f.toContinuousMap
      map_smul' := fun c g => L.map_smul c g.toContinuousMap
      monotone' := fun _ _ le => mo le }
  let μ := RealRMK.rieszMeasure F
  have ident (g : C(K, ℝ)) : ∫ k, g k ∂μ = L g :=
    RealRMK.integral_rieszMeasure F ⟨g, HasCompactSupport.of_compactSpace _⟩
  refine ⟨μ, ⟨?_⟩, by infer_instance, fun g hg => (ident g).trans (ann g hg)⟩
  have m := (ident 1).trans h1
  change ∫ _ : K, (1 : ℝ) ∂μ = 1 at m
  rw [integral_const,smul_eq_mul,mul_one,Measure.real] at m
  simpa [ENNReal.ofReal_toReal (measure_ne_top μ univ)] using congrArg ENNReal.ofReal m

#print axioms common_probability
end OrourkeSofa.Pressure

module

public import ConjectureLab.Orourke.RemoteExact

/-!
# Equality for a fixed passing body

For any one body, the occupied covers have the right limiting measure.
The universal surface-order bound on the missing sites at every scale
is also sufficient for that body to attain the supremum.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set Metric MeasureTheory Filter Topology RemoteGrid

noncomputable section

def occupancy (B : Set P) (k : ℕ) : ℕ := ((material (level_pos k)).occupied B).ncard

lemma filled_near {n : ℕ} (hn : 0 < n) (B : Set P) :
    (material hn).raw ((material hn).occupied B) ⊆ cthickening (step n) B := by
  rintro p hp
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  obtain ⟨x,hx,hxi⟩ := i.property
  refine mem_cthickening_of_dist_le p x _ B hx ((dist_pi_le_iff (step_nonneg n)).mpr ?_)
  intro k
  have hp₁ := abs_le.mp ((material hn).radius i.val _ hi k)
  have hx₁ := abs_le.mp ((material hn).radius i.val _ hxi k)
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [hp₁.1,hp₁.2,hx₁.1,hx₁.2]

lemma occupancy_limit {B : Set P} (hb : admissible B) :
    Tendsto (outer (occupancy B)) atTop (𝓝 (vol B)) := by
  let C := fun k => (material (level_pos k)).raw ((material (level_pos k)).occupied B)
  have hs : Tendsto (fun k : ℕ => step (2^k)) atTop (𝓝 0) := by
    simp only [step,Nat.cast_pow,Nat.cast_ofNat]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop 1
  have ht := (tendsto_measure_cthickening_of_isCompact (μ:=volume) hb.2.1).comp hs
  have hm : Tendsto (fun k => volume (C k)) atTop (𝓝 (volume B)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun k => measure_mono ((material (level_pos k)).body_covered hb.1))
      (fun k => measure_mono (filled_near (level_pos k) B))
  have he : outer (occupancy B) = (fun k => vol (C k)) := by
    funext k
    simp only [outer,occupancy,C,cover_vol,Nat.cast_pow,Nat.cast_ofNat]
  rw [he]
  exact (ENNReal.tendsto_toReal hb.2.1.measure_ne_top).comp hm

lemma upper_limit : Tendsto (outer A) atTop (𝓝 value) := by
  have hz : Tendsto (fun k : ℕ => (72:ℝ) / 2^k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop 72
  have hc := tendsto_const_nhds (x:=value) (f:= (atTop : Filter ℕ))
  have h := hc.add hz
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hc h (fun k => (finite_error k).2.1)
    (fun k => sub_le_iff_le_add'.mp (finite_error k).2.2.1)

theorem equality_limit {B : Set P} (hb : admissible B) :
    vol B = value ↔ Tendsto (fun k => outer A k - outer (occupancy B) k) atTop (𝓝 0) := by
  have h := upper_limit.sub (occupancy_limit hb)
  constructor
  · intro e
    rwa [e,sub_self] at h
  · intro ht
    exact (sub_eq_zero.mp (tendsto_nhds_unique h ht)).symm

theorem equality_iff {B : Set P} (hb : admissible B) :
    vol B = value ↔ ∀ n (hn : 0 < n),
      countAt hn ≤ ((material hn).occupied B).ncard + 72*n^2 := by
  refine ⟨fun he _ hn => equality_cost hn hb he,?_⟩
  intro h
  apply (equality_limit hb).mpr
  have hz : Tendsto (fun k : ℕ => (72:ℝ) / 2^k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop 72
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz ?_ ?_
  · intro k
    refine sub_nonneg.mpr (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity))
    exact (occupied_bound (level_pos k) hb).2
  · intro k
    have hc : (A k : ℝ) ≤ occupancy B k + 72*((2:ℝ)^k)^2 := by
      unfold A occupancy
      exact_mod_cast h _ (level_pos k)
    change outer A k - outer (occupancy B) k ≤ 72 / 2^k
    rw [outer,outer,← sub_div,div_le_iff₀ (by positivity)]
    rw [show (72:ℝ) / 2^k * ((2:ℝ)^k)^3 = 72*((2:ℝ)^k)^2 by field_simp]
    linarith

end
end OrourkeSofa.Remote

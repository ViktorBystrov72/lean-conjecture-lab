module

public import ConjectureLab.Orourke.RemoteRotated

/-!
# Exact distant-turn supremum in SO(3) and translations

The upper and lower statements concern the same integer at every scale.
The body and the end rotations in the definition of physicalVolumes have
no normalization restriction. See RemotePhysical.lean for the statement
of the wall and endpoint conditions.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set Matrix Filter Topology RemoteGrid

noncomputable section

variable {M : ℝ} {B : Set P}

theorem physical_eq (hM : 6 ≤ M) : physicalVolumes M = passingVolumes M := by
  ext v
  constructor
  · rintro ⟨B,hc,hb,⟨g,t,ha,hz,hw⟩,rfl⟩
    exact ⟨_,allowed_rotated hM hc hb ha hz hw,rotated_volume (initial_matrix hw) hc⟩
  · rintro ⟨B,⟨hc,hb,hm⟩,rfl⟩
    exact ⟨_,hc,hb,to_physical hM hm,rfl⟩

theorem strong_eq (M : ℝ) : physicalStrongVolumes M = physicalVolumes M := by
  ext v
  constructor
  · rintro ⟨B,hc,hb,h,rfl⟩
    exact ⟨_,hc,hb,h.weaken,rfl⟩
  · rintro ⟨B,hc,hb,h,rfl⟩
    exact ⟨_,hc,hb,h.strong,rfl⟩

lemma rotation_rigid {R : Mat} (h : R ∈ SO) (x y : P) :
    sqDist (R *ᵥ x) (R *ᵥ y) = sqDist x y := by
  obtain ⟨k,hk⟩ := some_chart R
  obtain ⟨hq,he⟩ := rep_matrix h hk
  have h' := rigid (g:=(rep k R,0)) hq x y
  simp only [world,add_zero] at h'
  rw [← he,matrix_action hq,matrix_action hq]
  exact h'

theorem physical_diameter (hM : 6 ≤ M) (hc : IsCompact B) (hb : IsConnected B)
    (hm : travels M B) : diameterSqLE B 33 := by
  obtain ⟨g,t,ha,hz,hw⟩ := hm
  obtain ⟨c,b,m⟩ := allowed_rotated hM hc hb ha hz hw
  intro x hx y hy
  rw [← rotation_rigid (initial_matrix hw) x y]
  exact diameter_bound c b hM m _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)

theorem physical_upper (hM : 6 ≤ M) (hc : IsCompact B) (hb : IsConnected B)
    (hm : travels M B) : vol B ≤ 6 - ∑' k, term A k := by
  obtain ⟨g,t,ha,hz,hw⟩ := hm
  have h := universal hM (allowed_rotated hM hc hb ha hz hw)
  rwa [rotated_volume (initial_matrix hw) hc] at h

theorem physical_value (hM : 6 ≤ M) :
    sSup (physicalVolumes M) = 6 - ∑' k, term A k := by
  rw [physical_eq hM]
  exact exact_value hM

theorem physical_strong_value (hM : 6 ≤ M) :
    sSup (physicalStrongVolumes M) = 6 - ∑' k, term A k := by
  rw [strong_eq,physical_value hM]

theorem physical_enclosure (hM : 6 ≤ M) {n : ℕ} (hn : 0 < n) :
    countAt hn / ((n : ℝ)+4)^3 ≤ sSup (physicalVolumes M) ∧
      sSup (physicalVolumes M) ≤ countAt hn / (n : ℝ)^3 := by
  rw [physical_eq hM]
  exact sharp_finite hM hn

theorem physical_equality (hM : 6 ≤ M) (hc : IsCompact B) (hb : IsConnected B)
    {g t : MatrixPose} (ha : enters B g) (hz : exits M B t) (hw : JoinedIn (legal M B) g t) :
    vol B = sSup (physicalVolumes M) ↔
      ∀ n (hn : 0 < n), countAt hn ≤
        ((material hn).occupied (recenter (rotated g.1 B) (supportMin (rotated g.1 B)))).ncard +
          72*n^2 := by
  rw [← necessary_and_sufficient hM (allowed_rotated hM hc hb ha hz hw),
    rotated_volume (initial_matrix hw) hc,physical_value hM]
  rfl

theorem physical_witness {n : ℕ} (hn : 0 < n) :
    ∃ S : Set (Index n), accepted hn S ∧ S.ncard = countAt hn ∧
      IsCompact ((material hn).solid S) ∧ IsConnected ((material hn).solid S) ∧
      vol ((material hn).solid S) = countAt hn / ((n : ℝ)+4)^3 ∧
      ∀ M : ℝ, 6 ≤ M → travelsStrong M ((material hn).solid S) := by
  obtain ⟨S,hs,he,⟨_,hc,hb,_⟩,hw,hv⟩ := build hn
  exact ⟨S,hs,he,hc,hb,hv,fun _ hM => to_physical_strong hM
    (change_strong hc hb (by norm_num : (6:ℝ) ≤ 7) hM ((strong_seven _).mpr hw))⟩

theorem physical_sequence : ∃ B : ℕ → Set P,
    (∀ k, IsCompact (B k) ∧ IsConnected (B k) ∧ vol (B k) = innerVolume A k ∧
      ∀ M : ℝ, 6 ≤ M → travelsStrong M (B k)) ∧
    Tendsto (fun k => vol (B k)) atTop (𝓝 (6 - ∑' k, term A k)) := by
  obtain ⟨B,h,t⟩ := passing_sequence
  exact ⟨B,fun k => ⟨(h k).1,(h k).2.1,(h k).2.2.1,
    fun _ hM => to_physical_strong hM ((h k).2.2.2 _ hM)⟩,t⟩

theorem physical_error (hM : 6 ≤ M) (k : ℕ) :
    0 ≤ (6 - ∑ i ∈ Finset.range k, term A i) - sSup (physicalVolumes M) ∧
      (6 - ∑ i ∈ Finset.range k, term A i) - sSup (physicalVolumes M) ≤ 72 / 2^k := by
  rw [physical_value hM]
  exact sharp_remainder k

end
end OrourkeSofa.Remote

module

public import ConjectureLab.Orourke.RemoteCorridor

/-!
# A forced event before the body can leave the lower floor

The closed cover argument works for every connected trace of poses.
There is no first-hitting-time or differentiability assumption.
-/

@[expose] public section

namespace OrourkeSofa.Remote

open Set

noncomputable section

def forwardX (p r : P) (g : Pose) := world g r 0 - world g p 0
def sweepY (p r : P) (g : Pose) := |world g r 1 - world g p 1|

variable {B : Set P} {M : ℝ} {g h : Pose}

theorem critical {p r : P} (hc : IsCompact B) (he : B.Nonempty)
    (ha : entry B g) (hz : leaves M B h)
    (hw : JoinedIn (settings M B) g h) (hstart : sweepY p r g ≤ forwardX p r g) :
    ∃ v ∈ settings M B, sweepY p r v ≤ forwardX p r v ∧ (∀ b ∈ B, world v b 2 ≤ 1) ∧
      (forwardX p r v ≤ sweepY p r v ∨ ∃ b ∈ B, M+1 ≤ world v b 1) := by
  let C := {v : Pose | sweepY p r v ≤ forwardX p r v} ∩
    (⋂ b ∈ B, {v : Pose | world v b 2 ≤ 1})
  let D := {v : Pose | forwardX p r v ≤ sweepY p r v} ∪
    {v : Pose | M+1 ≤ high B v}
  have cx : Continuous (forwardX p r) := (pose_coord r 0).sub (pose_coord p 0)
  have cy : Continuous (sweepY p r) := ((pose_coord r 1).sub (pose_coord p 1)).abs
  have hC : IsClosed C := (isClosed_le cy cx).inter
    (isClosed_iInter (fun b => isClosed_iInter (fun _ => isClosed_le (pose_coord b 2) continuous_const)))
  have hD : IsClosed D := (isClosed_le cx cy).union (isClosed_le continuous_const (high_cont hc))
  have hcov : range hw.somePath ⊆ C ∪ D := by
    rintro _ ⟨t,rfl⟩
    rcases le_total (forwardX p r (hw.somePath t)) (sweepY p r (hw.somePath t)) with a|a
    · exact Or.inr (Or.inl a)
    by_cases e : M+1 ≤ high B (hw.somePath t)
    · exact Or.inr (Or.inr e)
    refine Or.inl ⟨a,mem_iInter₂.mpr ?_⟩
    intro b hb
    exact ((hw.somePath_mem t).2 b hb).2.2.2.2.2.resolve_left
      (fun ht => e (ht.trans (height_bounds hc hb _).2))
  have hIn : (range hw.somePath ∩ C).Nonempty := by
    refine ⟨g,⟨0,hw.somePath.source⟩,hstart,mem_iInter₂.mpr ?_⟩
    exact fun b hb => (ha.2 b hb).2.2
  have hOut : (range hw.somePath ∩ D).Nonempty := by
    obtain ⟨a,ha'⟩ := he
    exact ⟨h,⟨1,hw.somePath.target⟩,Or.inr ((hz a ha').2.trans (height_bounds hc ha' h).2)⟩
  obtain ⟨v,⟨t,rfl⟩,hv,hd⟩ := isPreconnected_closed_iff.mp
    (isPreconnected_range hw.somePath.continuous) C D hC hD hcov hIn hOut
  refine ⟨_,hw.somePath_mem t,hv.1,mem_iInter₂.mp hv.2,?_⟩
  rcases hd with hd|hd
  · exact Or.inl hd
  · obtain ⟨b,hb,eb⟩ := high_point hc he (hw.somePath t)
    exact Or.inr ⟨b,hb,by rw [eb]; exact hd⟩

theorem corner (hb : IsConnected B) (hg : g ∈ settings M B) {p a : P} (hp : p ∈ B)
    (ha : a ∈ B) (hx : world g p 0 < 0) (hy : 1 < world g a 1) :
    ∃ b ∈ B, 0 ≤ world g b 0 ∧ world g b 1 ≤ 1 := by
  have h₁ := isClosed_le (continuous_const (y:=(0:ℝ))) (body_coord g 0)
  have h₂ := isClosed_le (body_coord g 1) (continuous_const (y:=(1:ℝ)))
  exact isPreconnected_closed_iff.mp hb.isPreconnected _ _ h₁ h₂
    (fun x h => (hg.2 x h).2.2.2.2.1)
    ⟨a,ha,((hg.2 a ha).2.2.2.2.1.resolve_right (not_le.mpr hy))⟩
    ⟨p,hp,((hg.2 p hp).2.2.2.2.1.resolve_left (not_le.mpr hx))⟩

end
end OrourkeSofa.Remote
